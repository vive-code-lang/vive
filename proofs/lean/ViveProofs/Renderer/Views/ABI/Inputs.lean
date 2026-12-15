-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Frame
import Vive.Core.Reference.FrameOccupancy.Composition.Contract
import ViveProofs.Renderer.Views.ABI.Caller
import ViveProofs.Renderer.Views.ABI.Signature
import ViveProofs.Renderer.Views.Storage

/-! Read the logical entry from caller operands. The mutable and
    immutable parameters retain their allocation, offset and byte
    count. A null empty view has no dereference. -/
namespace ViveProofs.Renderer.Views.ABI
open Vive Vive.Core Reference
open C.Views (Kind Mode Descriptor)
open C.Views.Public (Wrapper)
open FrameOccupancy.Composition (Shaped Inputs layout)
open Native.ViewC (kind?)

def viewOf (d : Descriptor) : ByteView :=
  let p := d.data.getD ⟨0,0⟩
  ⟨p.region,p.offset,d.len.toNat⟩

def logical : C.Views.Value → Reference.Value
  | .word x | .loan _ x => .word x
  | .aggregate xs => .record (xs.map fieldValue)
  | .view d => .byteView (viewOf d)

def Caller.logical (h : Caller) (n : Nat) : Slots :=
  ((h.inputs.map (some ∘ ABI.logical)) ++ List.replicate n none).toArray

def Valid (m : Memory) (d : Descriptor) : Prop :=
  d.len = 0 ∨ d.data.isSome ∧ Interleaving.valid m (viewOf d)

def Accepts (m : Memory) : Kind → C.Views.Value → Prop
  | .word,.word _ => True
  | .flag,.word n => n = 0 ∨ n = 1
  | .bytes _,.view d => Valid m d
  | _,_ => False

structure Operands (w : Wrapper) (h : Caller) (m : Reference.Memory) : Prop where
  size : h.inputs.length = w.inputs.length
  supplied : ∀ (i : Nat) mode x, w.inputs[i]? = some mode → h.inputs[i]? = some x → Accepts m mode.kind x

variable {m : Memory} {h : Caller} {w : Wrapper} {i : Nat} {d : Descriptor}

theorem Valid.holds (ok : Valid m d) : Holds m (.byteView (viewOf d)) (.view d) := by
  apply Holds.view
  · refine ⟨rfl,rfl,?_⟩
    cases ptr : d.data
    · have eq : d.len = 0 := ok.resolve_right (by simp [ptr])
      exact .inr ⟨rfl,by simp [viewOf,eq]⟩
    · simp [viewOf,ptr,ByteRegion.stored?]
  · rcases ok with nil | live
    · exact .inl (by simp [viewOf,nil])
    · exact .inr live.2

theorem Accepts.holds (ok : Accepts m k x) : Holds m (logical x) x := by
  cases k <;> cases x <;> first | contradiction | exact .word | exact Valid.holds ok

theorem Accepts.typed (ok : Accepts m k x) (ty : kind? t = some k) :
    Shaped rs (layout rs t) (logical x) ∧ (t.isByteView → ∃ d, logical x = .byteView d) := by
  unfold kind? at ty
  split at ty
  · rename_i flag
    subst t
    cases ty
    cases x <;> try contradiction
    exact ⟨.word,fun h => by contradiction⟩
  split at ty
  · rename_i domain
    cases ty
    cases x <;> try contradiction
    rw [wideLayout domain]
    exact ⟨.word,fun h => by cases t <;> contradiction⟩
  · split at ty <;> cases ty <;> cases x <;> try contradiction
    all_goals
      rename_i carrier value
      rw [Typed.octet_layout (t := t) (by rw [carrier]; rfl)]
      exact ⟨.bytes,fun _ => ⟨_,rfl⟩⟩

theorem input (hit : h.inputs[i]? = some x) :
    (h.logical n)[i]? = some (some (logical x)) ∧ (h.actuals n)[i]? = some (some x) := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp hit
  simp [Caller.logical,Caller.actuals,List.getElem?_append,hi,eq]

theorem vacancy (hi : h.inputs.length ≤ i) (bound : i < h.inputs.length+n) :
    (h.logical n)[i]? = some none := by
  simp [Caller.logical,List.getElem?_append,Nat.not_lt.mpr hi,show i-h.inputs.length<n by omega]

private theorem initial (ok : Operands w h m) (sig : SignatureOf decl w fits) (hit : decl.args[i]? = some a) :
    (a.live = false ∧ (h.logical w.outputs.length)[i]? = some none) ∨
    (a.live = true ∧ ∃ x k, (h.logical w.outputs.length)[i]? = some (some (logical x)) ∧
      kind? a.ty = some k ∧ Accepts m k x) := by
  by_cases pos : i < w.inputs.length
  · right
    have found := List.getElem?_eq_getElem pos
    obtain ⟨b,declared,enabled,ty⟩ := sig.input i _ found
    cases Option.some.inj (hit.symm.trans declared)
    have value := List.getElem?_eq_getElem (show i < h.inputs.length from ok.size.symm ▸ pos)
    exact ⟨enabled,_,_,(input value).1,ty,ok.supplied _ _ _ found value⟩
  · left
    have hi := (List.getElem?_eq_some_iff.mp hit).1
    rw [sig.arity] at hi
    obtain ⟨b,declared,off,_⟩ := sig.output (i-w.inputs.length) (by omega)
    rw [show w.inputs.length+(i-w.inputs.length)=i by omega] at declared
    cases Option.some.inj (hit.symm.trans declared)
    exact ⟨off,vacancy (by rw [ok.size];omega) (by rwa [ok.size])⟩

private theorem nth {s : Slots} (get : s[i]? = some x) : s[i]! = x := by
  simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,get]

theorem Operands.inputs (ok : Operands w h m) (sig : SignatureOf decl w fits) : Inputs rs decl (h.logical w.outputs.length) := by
  refine ⟨by simp [Caller.logical,sig.arity,ok.size],?_,?_,?_⟩
  · intro i a hit
    rcases initial ok sig hit with ⟨off,get⟩ | ⟨on,x,k,get,_⟩ <;> simp_all
  · intro i a hit live byte
    rcases initial ok sig hit with ⟨off,_⟩ | ⟨_,x,k,get,ty,v⟩
    · simp [live] at off
    obtain ⟨u,shape⟩ := (v.typed (rs := rs) ty).2 byte
    exact ⟨u,by rw [nth get,shape]⟩
  · intro i a hit live
    rcases initial ok sig hit with ⟨off,_⟩ | ⟨_,x,k,get,ty,v⟩
    · simp [live] at off
    exact ⟨_,nth get,(v.typed ty).1⟩

theorem Operands.storage (ok : Operands w h m) :
    Storage (w.inputs.length+n) m (h.logical n) (h.actuals n) := by
  have len : (h.logical n).size = w.inputs.length+n := by simp [Caller.logical,ok.size]
  refine ⟨len,by simp [Caller.actuals,ok.size],?_⟩
  intro i v found _
  by_cases hi : i < h.inputs.length
  · have x := List.getElem?_eq_getElem hi
    obtain ⟨source,target⟩ := input (n := n) x
    cases Option.some.inj (Option.some.inj (found.symm.trans source))
    have mode := List.getElem?_eq_getElem (show i < w.inputs.length from ok.size ▸ hi)
    exact ⟨_,target,(ok.supplied _ _ _ mode x).holds⟩
  · have hi' := (Array.getElem?_eq_some_iff.mp found).1
    have inside : i < h.inputs.length+n := by rwa [len,←ok.size] at hi'
    rw [vacancy (by omega) inside] at found
    cases found

end ViveProofs.Renderer.Views.ABI
