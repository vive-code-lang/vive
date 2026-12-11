-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.ResidentEdit.Model
import Vive.Core.Reference.FrameOccupancy.Composition.Contract

/-! The selected declaration fixes the resident representation and
    the number of state operands. Its input typing reconstructs
    the source operation's complete argument vector. -/
namespace Vive.Compiler.Correspondence.ResidentEdit
open Core Reference FrameOccupancy
open Composition (Layout layout Shaped)
variable {k : Kind} {n : Nat} {policy : RunPolicy} {mem : Memory}

def Kind.width : Kind → Nat | .child => 4 | _ => 2

private def accepts : Kind → Layout → Bool
  | .buffer,.buffer _ | .child,.buffer _ | .sparse,.indexed _ | .view _,.bytes => true
  | .array n,.product fields => n == fields.length
  | .cell,.cell _ => true
  | _,_ => false

private def has (rs : List Record) (d : Proc) (i : Nat) (check : Layout → Bool) :=
  d.args[i]?.any fun a => a.live && check (layout rs a.ty)

/-- Check the declared count without constructing the component layout. -/
private def ownerType (rs : List Record) (k : Kind) (ty : Ty) : Bool :=
  if let .array count _ := ty then k == .array count else accepts k (layout rs ty)

private theorem ownerType_sound (h : ownerType rs k ty = true) : accepts k (layout rs ty) = true := by
  unfold ownerType at h
  split at h
  · have eq := eq_of_beq h
    simp [eq,accepts,layout]
  · exact h

def Header (rs : List Record) (d : Proc) (k : Kind) (n : Nat) :=
  d.args.length = k.width + n ∧ d.args[0]?.any (fun a => a.live && ownerType rs k a.ty) = true ∧
    (List.range' 1 (k.width - 1)).all (fun i => has rs d i (· == .word)) = true

instance : Decidable (Header rs d k n) := by unfold Header; infer_instance

private theorem stored (typed : Composition.Inputs rs d args) (hit : has rs d i check) :
    ∃ l v, check l = true ∧ args[i]! = some v ∧ Shaped rs l v := by
  unfold has at hit
  cases found : d.args[i]? with
  | none => simp [found] at hit
  | some slot =>
    simp only [found,Option.any_some,Bool.and_eq_true] at hit
    obtain ⟨v,some_,shape⟩ := typed.stored _ _ found hit.1
    exact ⟨_,v,hit.2,some_,shape⟩

private theorem word (h : Header rs d k n) (typed : Composition.Inputs rs d args) (i : Nat) (mem : i ∈ List.range' 1 (k.width-1)) :
    ∃ w, args[i]! = some (.word w) := by
  obtain ⟨l,v,ok,slot,shape⟩ := stored typed (List.all_eq_true.mp h.2.2 _ mem)
  have : l = .word := eq_of_beq ok
  cases this
  cases shape
  exact ⟨_,slot⟩

private theorem range (s : Slots) : (List.range s.size).map (fun i => s[i]!) = s.toList := by
  apply List.ext_getElem
  · simp
  · intro i _ hit
    simp
    exact getElem!_pos s i hit

def stateAt (args : Slots) (width : Nat) := fun i => args[width+i]!

private theorem decompose (s : Slots) (size : s.size = width + n) :
    frame ((List.range width).map (fun i => s[i]!)) n (stateAt s width) = s := by
  have r := range s
  rw [size,List.range_add,List.map_append,List.map_map] at r
  unfold frame stateAt
  exact (congrArg List.toArray r).trans Array.toArray_toList

private theorem header (h : Header rs d k n) (typed : Composition.Inputs rs d args) :
    ∃ owner : Container, ∃ index, owner.kind = k ∧
      owner.header owner.value index = (List.range k.width).map (fun i => args[i]!) := by
  obtain ⟨lo,one⟩ := word h typed 1 (by cases k <;> simp [Kind.width, List.range'])
  have present : has rs d 0 (accepts k) := by
    have host := h.2.1
    unfold has
    cases hit : d.args[0]? <;> simp [hit] at host ⊢
    exact ⟨host.1,ownerType_sound host.2⟩
  obtain ⟨l,v,ok,zero_,shape⟩ := stored typed present
  unfold accepts at ok
  split at ok <;> try contradiction
  · cases shape
    change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!]
    rw [zero_,one]
    exact ⟨.buffer _ _,lo,rfl,rfl⟩
  · cases shape
    obtain ⟨count,two⟩ := word h typed 2 (by decide)
    obtain ⟨index,three⟩ := word h typed 3 (by decide)
    change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!,args[2]!,args[3]!]
    rw [zero_,one,two,three]
    exact ⟨.child _ _ lo count,index,rfl,rfl⟩
  · cases shape
    change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!]
    rw [zero_,one]
    exact ⟨.sparse _ _,lo,rfl,rfl⟩
  · cases shape
    change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!]
    rw [zero_,one]
    exact ⟨.view _ _,lo,rfl,rfl⟩
  · cases shape with
    | product size _ =>
      change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!]
      rw [zero_,one]
      exact ⟨.array _,lo,congrArg Kind.array ((eq_of_beq ok).trans size).symm,rfl⟩
  · cases shape
    change ∃ owner : Container, ∃ i, owner.kind = _ ∧ owner.header owner.value i = [args[0]!,args[1]!]
    rw [zero_,one]
    exact ⟨.cell _,lo,rfl,rfl⟩

theorem Header.input (h : Header rs d k n) (typed : Composition.Inputs rs d args) (policy : RunPolicy) (mem : Memory) :
    ∃ x : Input, x.owner.kind = k ∧ x.policy = policy ∧ x.mem = mem ∧ x.args n = args := by
  obtain ⟨owner,index,kind,slots⟩ := header h typed
  refine ⟨⟨owner,index,stateAt args k.width,policy,mem⟩,kind,rfl,rfl,?_⟩
  unfold Input.args
  rw [slots]
  exact decompose args (typed.arity.trans h.1)

end Vive.Compiler.Correspondence.ResidentEdit
