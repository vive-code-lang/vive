-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ScalarC.Hosted.Adapter
import ViveProofs.Renderer.Hosted.Contract
import ViveProofs.Renderer.Slots

/-! The actual C call reads exactly the live inputs into the provider's
    argument vector. Its adapter publishes exactly the promised stages. -/
namespace ViveProofs.Renderer.Hosted
open Vive.Core Native Reference
open Vive.C.Scalar
open Vive.C.Scalar.Foreign (Handler Reply)
open ScalarC.Hosted
variable {ps : Ports} {handler : Handler} {i : Nat} {reply : Reply} {s : Slots} {cells : Store}

def Matches (ps : Ports) (required : Port → Bool) (s : Slots) (cells : Store) :=
  ∀ (i : Nat) port, ps[i]? = some port → ∃ old, cells i = some ⟨.u64,old,true⟩ ∧
    (required port → ∃ x : UInt64, old = some (x.toNat : Int) ∧ s[i]! = some (.word x))

abbrev Incoming (ps : Ports) := Matches ps Port.initial
abbrev Outgoing (ps : Ports) (ok : Bool) := Matches ps (·.live ok)

private theorem needed (h : some i ∈ positions ps) : ∃ port, ps[i]? = some port ∧ port.initial := by
  obtain ⟨⟨port,j⟩,mem,some_⟩ := List.mem_map.mp h
  change (if port.initial then some j else none) = some i at some_
  split at some_
  · rename_i flag
    cases Option.some.inj some_
    exact ⟨port,List.mem_zipIdx_iff_getElem?.mp mem,flag⟩
  · contradiction

theorem read_value {x : UInt64} (found : cells i = some ⟨.u64,some x.toNat,true⟩) :
    Vive.C.Scalar.Foreign.read cells i = some x := by
  have fits : CType.u64.Fits x.toNat := word_range x
  simp [Vive.C.Scalar.Foreign.read,found,guard]
  rw [if_pos fits]; rfl

private theorem both (live : Incoming ps s cells) (expected : some i ∈ positions ps) :
    ∃ n, Vive.C.Scalar.Foreign.read cells i = some n ∧ ScalarC.Hosted.read s i = some n := by
  obtain ⟨port,pos,flag⟩ := needed expected
  obtain ⟨_,store,held⟩ := live i port pos
  obtain ⟨x,rfl,slot⟩ := held flag
  exact ⟨x,read_value store,by unfold ScalarC.Hosted.read; rw [← CallInventory.value_eq_join,slot]⟩

theorem captured (shape : Signature handler ps) (live : Incoming ps s cells) :
    handler.capture cells = some (arguments ps s) := by
  have has : ∀ i ∈ handler.operands.filterMap id, (Vive.C.Scalar.Foreign.read cells i).isSome := by
    intro i hi
    obtain ⟨_,mem,rfl⟩ := List.mem_filterMap.mp hi
    obtain ⟨_,read,_⟩ := both live (shape.1 ▸ mem)
    simp [read]
  rw [Handler.capture,if_pos has,Handler.inputs,shape.1]
  apply congrArg (fun xs : List (Option UInt64) => some xs.toArray)
  apply List.map_congr_left
  intro arg mem
  cases arg with
  | none => rfl
  | some i =>
    obtain ⟨_,left,right⟩ := both live mem
    exact left.trans right.symm

@[simp] theorem produce_size : (produce ps s reply).size = ps.length := by simp [produce]

theorem produced_at (pos : ps[i]? = some port) :
    (produce ps s reply)[i]! =
      if port.live reply.ok then if port.initial then s[i]! else (reply.get i).map Value.word else none := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp pos
  rw [getElem!_pos _ _ (by simp [h])]
  simp [produce]

theorem copies (shape : Signature handler ps) (ok : Bool) : Copies handler ps ok := by
  cases ok
  · exact shape.2.2.2
  · exact shape.2.2.1

theorem updates (shape : Signature handler ps) (pos : ps[i]? = some port) :
    handler.updated cells reply i = if port.write reply.ok then
      (reply.get i).map (fun x => ⟨.u64,some x.toNat,true⟩) else cells i := by
  have what := (copies shape reply.ok).2 (port,i) (List.mem_zipIdx_iff_getElem?.mpr pos)
  unfold Handler.updated
  rw [what]
  cases port.write reply.ok <;> rfl

theorem staged_valid (shape : Signature handler ps) (live : Incoming ps s cells) (sup : Writes ps reply) :
    handler.valid cells reply := by
  rintro ⟨i,j⟩ h
  obtain ⟨equal,active⟩ := (copies shape reply.ok).1 (i,j) h
  change i = j at equal
  subst j
  cases pos : ps[i]? with
  | none => simp [pos] at active
  | some port =>
    have flag : port.write reply.ok := by simpa [pos] using active
    obtain ⟨_,cell,_⟩ := live i port pos
    exact ⟨by simp [cell],sup i port pos flag⟩

theorem publication (shape : Signature handler ps) (live : Incoming ps s cells) (sup : Writes ps reply) :
    handler.finish cells reply = some (handler.updated cells reply) ∧
      Outgoing ps reply.ok (produce ps s reply) (handler.updated cells reply) := by
  refine ⟨if_pos (staged_valid shape live sup),?_⟩
  intro i port pos
  rw [updates shape pos,produced_at pos]
  obtain ⟨old,cell,read⟩ := live i port pos
  by_cases used : port.live reply.ok
  · by_cases init : port.initial
    · obtain ⟨v,rfl,arg⟩ := read init
      simp [Port.write,init,used,cell,arg]
    · obtain ⟨v,value⟩ := Option.isSome_iff_exists.mp (sup i port pos (by simp [Port.write,init,used]))
      simp [Port.write,init,used,value]
  · simp [Port.write,used,cell]

theorem requested (a : ScalarC.Hosted.Adapter registry p texts name symbol)
    (live : Incoming (ports a.proc.decl) s cells) :
    Vive.C.Scalar.Foreign.request texts symbol cells =
      some ⟨a.handler.symbol,arguments (ports a.proc.decl) s,a.handler.finish cells⟩ := by
  simp [Vive.C.Scalar.Foreign.request,Handler.request,a.resolved,captured a.shape live]

/-- A response that initializes the declared outputs yields a defined
    result, matched to the exact Reference provider commit. -/
theorem inspected (a : ScalarC.Hosted.Adapter registry p texts name symbol)
    (live : Incoming (ports a.proc.decl) s cells)
    (answer : host a.handler.symbol (arguments (ports a.proc.decl) s) = reply)
    (sup : Writes (ports a.proc.decl) reply) :
    ∃ out, Vive.C.Scalar.Foreign.invoke texts symbol cells host = some (reply.ok,out) ∧
      Outgoing (ports a.proc.decl) reply.ok (Provider.commit a.proc.decl s (staged a.proc.decl.args.length reply) reply.ok) out := by
  obtain ⟨yes,held⟩ := publication a.shape live sup
  rw [produced] at held
  refine ⟨_,?_,held⟩
  simp [Vive.C.Scalar.Foreign.invoke,requested a live,answer,yes]

end ViveProofs.Renderer.Hosted
