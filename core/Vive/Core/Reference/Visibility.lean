-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Primitive
import Vive.Core.IR.Operands

/-! Project a frame to the slots retained by a transformation. Executing a
primitive whose operands belong to the projection commutes with projecting
its result, including refusal, memory effects and individual slot updates. -/

namespace Vive.Core.Reference.Visibility

abbrev Mask := Nat → Bool

variable {edit : Value → Option Value}

def project (m : Mask) (edit : Value → Option Value) (s : Slots) : Slots :=
  s.mapIdx fun i v => if m i then v else v.bind edit

def effect (m : Mask) (edit : Value → Option Value) (e : Effect) := {e with slots := project m edit e.slots}

def argument (m : Mask) : Arg → Bool
  | .lit _ => true
  | .reg i => m i

/-- Variable-length operands use membership over the same position lists as
the interpreter. Other operations share the compiler's operand traversal. -/
def exposed (m : Mask) : Op → Bool
  | .endLoans _ => true
  | .fromWords dst xs => m dst && xs.all (argument m)
  | .pack i xs | .unpack i xs | .inject i _ xs | .caseOf i _ xs _ => m i && xs.all m
  | .call _ _ xs ws => xs.all m && ws.all fun w =>
      m xs[w.position]! && argument m w.start && argument m w.count
  | .openWindow ⟨dst,src,start,count,series⟩ => m dst && m src && argument m start && argument m count &&
      series.all fun v => argument m v.pitch && argument m v.rows && argument m v.index
  | op => op.foldOperands true (fun b _ i => b && m i) (fun b a => b && argument m a)

@[simp] theorem size : (project m edit s).size = s.size := by simp [project]

theorem get (h : m i = true) : (project m edit s)[i]? = s[i]? := by simp [project,h]

theorem live (h : m i = true) : liveAt (project m edit s) i = liveAt s i := by simp [liveAt,get h]

theorem word (h : argument m a = true) : readArg (project m edit s) a = readArg s a := by
  cases a <;> simp_all [argument,readArg,live]

theorem reg (h : m i = true) : readArg (project m edit s) (.reg i) = readArg s (.reg i) := word h

theorem integer (h : argument m a = true) : readInteger (project m edit s) a = readInteger s a := by
  cases a <;> simp_all [argument,readInteger,live]

theorem write (h : m i = true) : project m edit (s.set! i v) = (project m edit s).set! i v := by
  simp [project,Array.set!_eq_setIfInBounds,h]

theorem hidden_write (h : m i = false) :
    project m edit (s.set! i v) = (project m edit s).set! i (v.bind edit) := by
  simp [project,Array.set!_eq_setIfInBounds,h]

theorem clear : project m edit (s.set! i none) = (project m edit s).set! i none := by
  simp [project,Array.set!_eq_setIfInBounds]

private theorem map_result (x : Result α) (k : α → Result β) (f : β → γ) :
    (x >>= k).map f = (x >>= fun a => (k a).map f) := by cases x <;> rfl

private theorem map_pure (x : α) (f : α → β) : (pure x : Result α).map f = pure (f x) := rfl

private theorem scalar (h : exposed m (.scalar dst i) = true) :
    m dst = true ∧ scalarResult (project m edit s) i = scalarResult s i := by
  cases i <;>
    simp [exposed,Operation.foldOperands,Operation.traverse,ScalarOp.traverse] at h <;>
    simp_all [scalarResult,readPlace,readRoot,readFloat,live,word,reg,integer]

private theorem map_throw (e : String) (f : α → β) : (throw e : Result α).map f = throw e := rfl

private theorem step_effect (m : Mask) (b : Bool) (s : Slots) (k : Memory) :
    effect m edit ⟨b,s,k⟩ = ⟨b,project m edit s,k⟩ := rfl

private theorem bind_step (x : Result α) (f g : α → Result Effect)
    (next : ∀ a, g a = (f a).map (effect m edit)) :
    (x >>= g) = (x >>= f).map (effect m edit) := by rw [map_result,funext next]

private theorem map_reads {xs : List α} {f g : α → Result β}
    (agree : ∀ i ∈ xs, f i = g i) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp agree
    simp only [List.mapM_cons,first,ih more]

private theorem fields (h : ∀ i ∈ xs, m i = true) :
    (xs : List Nat).mapM (liveAt (project m edit s)) = xs.mapM (liveAt s) :=
  map_reads (fun _ hi => live (h _ hi))

private theorem words (h : ∀ i ∈ xs, argument m i = true) :
    (xs : List Arg).toArray.mapM (readArg (project m edit s)) = xs.toArray.mapM (readArg s) := by
  have eq : xs.mapM (readArg (project m edit s)) = xs.mapM (readArg s) :=
    map_reads (fun _ hi => word (h _ hi))
  simp only [List.mapM_toArray,eq]

theorem clear_many (xs : List Nat) :
    project m edit (xs.foldl (fun s i => s.set! i none) s) =
      xs.foldl (fun s i => s.set! i none) (project m edit s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,ih,clear]

theorem writes {xs : List Nat} {vs : List Value} (convert : Value → Value)
    (included : ∀ i ∈ xs, m i = true) :
    let install := fun (s : Slots) (x : Nat × Value) => s.set! x.1 (some (convert x.2))
    project m edit ((xs.zip vs).foldl install s) = (xs.zip vs).foldl install (project m edit s) := by
  induction xs generalizing vs s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨h,hs⟩ := List.forall_mem_cons.mp included
    cases vs with
    | nil => rfl
    | cons v vs =>
      dsimp only
      simp only [List.zip_cons_cons, List.foldl_cons, ih hs, write h]

private theorem write_fields (included : ∀ i ∈ xs, m i = true) :
    project m edit (((xs : List Nat).zip vs).foldl (fun (s : Slots) (x : Nat × Value) => s.set! x.1 (some x.2)) s) =
      (xs.zip vs).foldl (fun (s : Slots) x => s.set! x.1 (some x.2)) (project m edit s) :=
  writes id included

private theorem write_refs (included : ∀ i ∈ xs, m i = true) :
    project m edit (((xs : List Nat).zip vs).foldl (fun (s : Slots) (x : Nat × Value) => s.set! x.1 (some (.reference x.2))) s) =
      (xs.zip vs).foldl (fun (s : Slots) x => s.set! x.1 (some (.reference x.2))) (project m edit s) :=
  writes Value.reference included

private theorem window (origin : argument m a)
    (all : Option.all (fun v => argument m v.pitch && argument m v.rows && argument m v.index) seq) :
    readWindowStart (project m edit s) a extent width seq = readWindowStart s a extent width seq := by
  cases seq <;> simp_all [readWindowStart,word]

set_option maxHeartbeats 1800000 in
theorem primitive (h : exposed m op) :
    runOp policy (project m edit s) mem op = (runOp policy s mem op).map (effect m edit) := by
  cases op
  case scalar dst i =>
    obtain ⟨target,same⟩ := scalar h (s := s) (edit := edit)
    simp only [runOp,same,map_result]
    congr 1
    funext value
    cases value <;> simp only [map_pure,step_effect,write target]
  case' destination v | object v | host v => cases v
  all_goals simp [exposed,Operation.foldOperands,Operation.traverse] at h
  all_goals dsimp only [runOp,newOwner,destinationOp,objectOp,hostOp,HostView.Operation.destination]
  all_goals try simp only [readByteView,readLength,readIndexed,readWords,readBuffer,readCompact,readSlice,
    variantAt,readPlace,readRoot,readInteger,lendOctets,returnOctets,hostResult,equalViewValues,wordSliceValues,arena,live,word,reg,fields,words,window,h]
  case' pack | inject => rw [fields h.2]
  case' fromWords => simp only [words h.2]
  all_goals repeat' first
    | apply bind_step; intro _
    | solve | simp only [map_throw,map_pure,step_effect,clear,write,clear_many,write_fields,write_refs,h]
    | split
    | simp only [live,word,h]
  all_goals first
    | solve | simp only [map_pure,step_effect,write_fields h.2,write_refs h.2,clear]
    | simp_all only [Option.some.injEq,map_pure,step_effect,write]
end Vive.Core.Reference.Visibility
