-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Catalog.Unicode
import ViveProofs.Libraries.Authored.Characters
import Vive.Core.Reference.Library.UTF8.Encoding.Inverse

/-! The checked word conversion and the selected encoder agree
    on Unicode scalar values. An encoded word decodes to the
    same scalar; re-encoding an iterator result recovers the bytes. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Unicode
open Reference.Library
open UTF8.Encoding
open Collection (Input)
variable (lib : Inventory files)
structure Family where
  cast : Worker lib "utf8_scalar_from_word" [] Catalog.Unicode.cast
  raw : Worker lib "utf8_scalar_value" [] Catalog.Unicode.value
  encode : Worker lib "utf8_scalar_encode" [] Catalog.Unicode.encode
  space : Worker lib "utf8_scalar_is_whitespace" [] Catalog.Unicode.space
def certify : Result (Family lib) := do
  let read n r := Worker.read lib n [] r
  return ⟨←read _ _,←read _ _,←read _ _,←read _ _⟩

variable {lib} (f : Family lib) (r : Input)
abbrev number := code r
def field := Bytes.Lanes.bytes (wire (number r))
abbrev observe (r : Input) (out : List Reference.Value) := Collection.Laws.observed r [Plan.token] out.length (some out)
def build := Collection.Laws.observed r [Plan.input] 1 (if UTF8.unicode (number r) then some [box r] else none)
structure Encoded : Prop where
  value : f.raw.runs (observe r [val r])
  bytes : f.encode.runs (observe r (outputs (number r)))
  exact : UTF8.Scalar (field r) (len (number r))
  readback : UTF8.codePoint (field r)=number r
  padding : ∀ i, len (number r)≤i → i<8 → field r i=0
  space : f.space.runs (observe r [.word (if UTF8.Encoding.space (number r) then 1 else 0)])
theorem Family.roundTrip (f : Family lib) (r : Input) :
    f.cast.runs (build r) ∧ (UTF8.unicode (number r) → Encoded f r) := by
  refine ⟨?_,fun valid => ⟨?_,?_,leading valid,readback valid,?_,?_⟩⟩
  · unfold build number; rw [←UTF8.Encoding.cast]; exact f.cast.executes _
  · change f.raw.runs (Collection.Laws.observed _ _ 1 _)
    rw [←value_]; exact f.raw.executes _
  · change f.encode.runs (Collection.Laws.observed _ _ 2 (some (outputs (code r))))
    rw [←encoded r valid]; exact f.encode.executes _
  · intro i high bound
    change Bytes.Lanes.lane (Bytes.Lanes.buffer _ _) (7-i)=0
    rw [Bytes.Lanes.raw _ _ (by omega),show 7-(7-i)=i by omega,if_neg (Nat.not_lt.mpr high)]
  · change f.space.runs (Collection.Laws.observed _ _ 1 (some [Reference.Value.word (if UTF8.Encoding.space (code r) then 1 else 0)]))
    rw [←whitespace]; exact f.space.executes _
open UTF8.Characters (Cursor Letter)
def selected (s : Cursor) (a : Letter) : Input := {s.text with scalar := fun _ => a.code.toUInt64}
def original (s : Cursor) (a : Letter) :=
  let w := Bytes.Lanes.buffer (UTF8.Characters.stream s.text a) a.width
  observe (selected s a) [.word w,.word a.width.toUInt64]
theorem Family.reencode (f : Family lib) (workers : Characters.Family other) (s : Cursor) (hit : s.item b=some a) :
    (workers.advance idx b).runs (UTF8.Characters.spec idx b s) ∧ f.encode.runs (original s a) := by
  have v := (s.chosen hit).valid
  have e : number (selected s a)=a.code := UInt64.toNat_ofNat_of_lt' (by change a.code<2^64; have := v.unicode.1; omega)
  have result := (f.roundTrip (selected s a)).2 (by rw [e]; exact v.unicode)
  have one : wire a.code=Bytes.Lanes.buffer (UTF8.Characters.stream s.text a) a.width := by
    rw [v.point,reproduced v.scalar,←v.width]
  have size : len a.code=a.width := by rw [v.point,(restore v.scalar).1,v.width]
  exact ⟨(workers.advance idx b).executes s,by simpa [original,outputs,e,one,size] using result.bytes⟩
end Unicode

end ViveProofs.Libraries.Authored
