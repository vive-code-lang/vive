-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.ABI.Inputs

/-! The library's declared input and output positions determine
    the parsed host modes and the actual word or view at each
    supplied position. -/
namespace ViveProofs.Renderer.Views.Services
open Vive Vive.Core
open C.Views (Kind Mode)
open C.Views.Public (Wrapper)
open ABI (Caller Signature)
variable {w : Wrapper} {d : Proc} {kinds : List Kind} {h : Caller}

def ty : Kind → Ty
  | .word => .word
  | .flag => .boolean
  | .loan => .ref .word
  | .bytes false => .bytes
  | .bytes true => .mutbytes

private theorem kind {k v : Kind} (h : Native.ViewC.kind? (ty k) = some v) : v = k := by
  cases k with
  | word => cases h; rfl
  | loan | flag => cases h
  | bytes edit => cases edit <;> cases h <;> rfl

def frame (d : Proc) (kinds : List Kind) (n : Nat) :=
  d.args.map (fun x => (x.ty,x.live)) = kinds.map (fun k => (ty k,true)) ++ List.replicate n (.word,false)

theorem form (sig : Signature d w) (pattern : frame d kinds width) :
    w.inputs.map Mode.kind = kinds ∧ w.outputs.length = width := by
  have count : d.args.length = kinds.length + width := by simpa using congrArg List.length pattern
  have rejects := congrArg (fun xs => (xs.filter (fun x : Ty × Bool => !x.2)).length) pattern
  have nil : kinds.filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
  have missing : (d.args.filter (!·.live)).length = width := by
    simpa [List.filter_map,Function.comp_def,nil] using rejects
  have n := sig.inactive.symm.trans missing
  have sizes := sig.arity
  have len : w.inputs.length = kinds.length := by omega
  refine ⟨List.ext_getElem (by simp [len]) ?_,n⟩
  intro i _ hi
  have idx := List.getElem?_eq_getElem (show i < w.inputs.length from len.symm ▸ hi)
  obtain ⟨v,slot,_,matched⟩ := sig.input _ _ idx
  have tagged := congrArg (fun args : List (Ty × Bool) => args[i]?) pattern
  have eq : v.ty = ty kinds[i] := by
    simp [slot,List.getElem?_append,hi] at tagged
    exact tagged.1
  rw [eq] at matched
  simpa using kind matched

def word (h : Caller) (i : Nat) : UInt64 := match h.inputs[i]? with
  | some (.word x) => x
  | _ => 0

def operand (h : Caller) : Kind × Nat → C.Views.Value
  | (.word,i) | (.flag,i) => .word (word h i)
  | (.loan,i) => .loan none (word h i)
  | (.bytes _,i) => .view (h.view i)

theorem inputs (ok : ABI.Operands w h m) (layout : w.inputs.map Mode.kind = kinds) :
    h.inputs = kinds.zipIdx.map (operand h) := by
  subst kinds
  apply List.ext_getElem (by simp [ok.size])
  intro i hi _
  have j : i < w.inputs.length := ok.size ▸ hi
  have h_ := ok.supplied i _ _ (List.getElem?_eq_getElem j) (List.getElem?_eq_getElem hi)
  simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
  cases hit : h.inputs[i] <;> cases k : w.inputs[i].kind <;> simp [ABI.Accepts,hit,k] at h_
  all_goals simp [operand,word,Caller.view,hi,hit]

theorem validView (ok : ABI.Operands w h m) (layout : w.inputs.map Mode.kind = .bytes edit :: kinds) :
    ABI.Valid m (h.view 0) := by
  have first := congrArg List.head? layout
  cases decl : w.inputs with
  | nil => simp [decl] at first
  | cons mode tail =>
    have kind_ : mode.kind = .bytes edit := by simpa [decl] using first
    have arg := inputs ok layout
    have hit : h.inputs[0]? = some (.view (h.view 0)) := by
      calc
        _ = ((C.Views.Kind.bytes edit :: kinds).zipIdx.map (operand h))[0]? := congrArg (fun p : List C.Views.Value => p[0]?) arg
        _ = _ := rfl
    simpa [kind_,ABI.Accepts] using ok.supplied 0 mode _ (by simp [decl]) hit

abbrev view (h : Caller) := ABI.viewOf (h.view 0)
abbrev bytes (h : Caller) (m : Reference.Memory) := Reference.Library.Bytes.byte m (view h)

theorem backed (ok : ABI.Valid m (h.view 0)) : Backed m (view h) := by
  rcases ok with e | ⟨_,live⟩
  · exact .inl (by simp [view,ABI.viewOf,e])
  · exact .inr live

/-- Each octet used by the library specification comes from the
    supplied C pointer, at its offset in the host allocation. -/
theorem inputByte (ok : ABI.Valid m (h.view 0)) (i : UInt64) (inside : i.toNat < (view h).length) :
    (h.view 0).load? m.regions i = some (bytes h m i.toNat) := by
  cases ok.holds with
  | view enc live => exact enc.read (live.live inside) inside

end ViveProofs.Renderer.Views.Services
