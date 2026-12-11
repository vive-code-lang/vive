-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Outputs
import ViveProofs.Except
import Std.Data.HashSet.Lemmas

/-! A transferred input may survive on a Core exit. A retained input is
    never a fresh result. The two physical streams preserve slot order. -/
namespace ViveProofs.Surface.ProviderOutputs
open Vive.Surface
open Provider

abbrev Held := List (Nat × Vive.Core.Ty)
abbrev Row := Formal × Nat

def offered (fs : Array Formal) (taken : Std.HashSet Nat) (success : Bool) : List Row :=
  fs.zipIdx.toList.filter (fun (f,i) => outputOn f success (taken.contains i))

def Eligible (fs : Array Formal) (taken : Std.HashSet Nat) (success : Bool) (f : Formal) (i : Nat) : Prop :=
  fs[i]? = some f ∧ (if success then f.ok else f.err) = true ∧ (f.entry = false ∨ i ∈ taken)

theorem offered_iff : (f,i) ∈ offered fs taken success ↔ Eligible fs taken success f i := by
  simp only [offered,List.mem_filter,Array.mem_toList,outputOn,liveOn,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Eligible,Std.HashSet.mem_iff_contains]
  constructor
  · rintro ⟨mem,rest⟩
    obtain ⟨_,bound,eq⟩ := Array.mem_zipIdx mem
    exact ⟨by simp [eq,show i < fs.size by simpa using bound],rest⟩
  · rintro ⟨pos,rest⟩
    exact ⟨Array.mem_of_getElem? (i := i) (by simp [Array.getElem?_zipIdx,pos]),rest⟩

inductive Partition : List Row → List Nat → Held → Prop
  | empty : Partition [] [] []
  | word (kind : f.ty = .word) (rest : Partition rs ws os) : Partition ((f,i)::rs) (i::ws) os
  | owner (kind : f.ty ≠ .word) (rest : Partition rs ws os) : Partition ((f,i)::rs) ws ((i,f.ty)::os)

private theorem fold (rows : List Row) (use : Row → Bool) :
    let result := rows.foldr (fun (f,i) (words,held) =>
      if !use (f,i) then (words,held)
      else if f.ty == .word then (i::words,held)
      else (words,(i,f.ty)::held)) ([],[])
    Partition (rows.filter use) result.1 result.2 := by
  induction rows with
  | nil => exact .empty
  | cons x xs ih =>
    obtain ⟨f,i⟩ := x
    cases on : use (f,i) <;> simp only [List.foldr_cons,List.filter_cons,on,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte]
    · exact ih
    · by_cases tag : f.ty = .word
      · rw [if_pos (beq_iff_eq.mpr tag)]
        exact .word tag ih
      · rw [if_neg (mt beq_iff_eq.mp tag)]
        exact .owner tag ih

theorem partition (h : splitSlots fs taken success = (words,held)) :
    Partition (offered fs taken success) words held := by
  have ordered := fold fs.zipIdx.toList (fun (f,i) => outputOn f success (taken.contains i))
  rw [Array.foldr_toList] at ordered
  change Partition (offered fs taken success) (splitSlots fs taken success).1 (splitSlots fs taken success).2 at ordered
  rwa [h] at ordered

/-- The two streams together contain exactly the original slots. -/
theorem Partition.covers (p : Partition rows words held) :
    (words ++ held.map Prod.fst).Perm (rows.map Prod.snd) := by
  induction p with
  | empty => rfl
  | word _ _ ih => exact ih.cons _
  | owner _ _ ih => exact List.perm_middle.trans (ih.cons _)

/-- Follow the constructor's field order, taking the next output of that class. -/
inductive Placement (env : TypeEnv) (owners : Owners) :
    List Ty → List Nat → Held → List Nat → Prop
  | done : Placement env owners [] [] [] []
  | word (carrier : physical env owners t = .ok .word)
      (rest : Placement env owners ts ws os slots) :
      Placement env owners (t::ts) (i::ws) os (i::slots)
  | owner (carrier : physical env owners t = .ok ty) (kind : ty ≠ .word)
      (rest : Placement env owners ts ws os slots) :
      Placement env owners (t::ts) ws ((i,ty)::os) (i::slots)

theorem Placement.covers (p : Placement env owners ts words held slots) :
    slots.Perm (words ++ held.map Prod.fst) := by
  induction p with
  | done => rfl
  | word _ _ ih => exact ih.cons _
  | owner _ _ _ ih => exact (ih.cons _).trans List.perm_middle.symm

private theorem assign (count : words.length + held.length = ts.length)
    (hit : assignSlots env owners callee success ts words held acc = .ok out) :
    ∃ slots, Placement env owners ts words held slots ∧ out.toList = acc.toList ++ slots := by
  induction ts generalizing acc words held with
  | nil =>
    obtain ⟨rfl,rfl⟩ : words = [] ∧ held = [] := by simpa using count
    have same : acc = out := Except.ok.inj hit
    exact ⟨[],.done,by simp [same]⟩
  | cons t ts ih =>
    unfold assignSlots at hit
    obtain ⟨ty,phys,hit⟩ := except_bind_ok_iff.mp hit
    by_cases tag : ty = .word
    · subst ty
      cases words with
      | nil => simp at hit
      | cons i rest =>
        simp at hit
        obtain ⟨slots,p,map⟩ := ih (by simp only [List.length_cons] at count; omega) hit
        exact ⟨_,.word phys p,by simpa using map⟩
    · cases held with
      | nil => simp [tag] at hit
      | cons x rest =>
        obtain ⟨i,carrier⟩ := x
        by_cases same : carrier = ty
        · subst carrier
          simp [tag] at hit
          obtain ⟨slots,p,map⟩ := ih (by simp only [List.length_cons] at count; omega) hit
          exact ⟨_,.owner phys tag p,by simpa using map⟩
        · simp [tag,same] at hit

def Opens (env : TypeEnv) (sig : FunctionType) (success : Bool) (ts : Array Ty) : Prop :=
  success = true ∧ ts.size = 1 ∧ sig.params.any (env.isResource ·.2) = false

/-- Opening a single owner can discard a status word. Otherwise a scalar
    without a physical word must come from a singleton declaration. -/
inductive Projection (env : TypeEnv) (owners : Owners) (sig : FunctionType)
    (success : Bool) (ts : Array Ty) : List Nat → Held → EdgePlan → Prop
  | ordinary (placement : Placement env owners ts.toList words held slots.toList) :
      Projection env owners sig success ts words held {outputs := slots}
  | scalar (fixed : singleton env ts = some n) :
      Projection env owners sig success ts [] [] {singleton := some n}
  | bundled (one : (ts.filter env.isResource).toList = [resource])
      (carrier : physical env owners resource = .ok ty)
      (fixed : singleton env (ts.filter (!env.isResource ·)) = some n) :
      Projection env owners sig success ts [] [(i,ty)] {outputs := #[i], singleton := some n}
  | acquisition (one : (ts.filter env.isResource).toList = [resource])
      (carrier : physical env owners resource = .ok ty)
      (opening : Opens env sig success ts) (status : words.length ≤ 1) :
      Projection env owners sig success ts words [(i,ty)] {outputs := #[i]}

private theorem ordinary (hit :
    (if words.length + held.length = ts.size then do
      return {outputs := ← assignSlots env owners callee success ts.toList words held #[]}
    else Except.error err) = .ok edge) :
    Projection env owners sig success ts words held edge := by
  split at hit
  · next count =>
    obtain ⟨slots,mapped,eq⟩ := except_bind_ok_iff.mp hit
    cases eq
    obtain ⟨out,p,seq⟩ := assign (by simpa using count) mapped
    exact .ordinary (seq ▸ p)
  · contradiction

/-- The successful projector follows the constructor order or one of the
    three forms with at most one physical payload slot. -/
theorem projected (split : splitSlots plan.formals taken success = (words,held))
    (hit : ownerEdge env owners sig plan taken success ts = .ok edge) :
    Projection env owners sig success ts words held edge := by
  unfold ownerEdge at hit
  simp only [split,Bool.and_eq_true,List.isEmpty_iff,pure_bind,refused_bind,beq_iff_eq] at hit
  split at hit
  · next empty =>
    obtain ⟨rfl,rfl⟩ := empty
    split at hit
    · next n fixed =>
      cases hit
      exact .scalar fixed
    · exact ordinary hit
  · split at hit
    · next i carrier =>
      split at hit
      · next resource one =>
        generalize fixed : (if words = [] then singleton env (ts.filter (!env.isResource ·)) else none)
          = constant at hit
        split at hit
        · next chosen =>
          obtain ⟨expected,phys,hit⟩ := except_bind_ok_iff.mp hit
          split at hit
          · next same =>
            cases hit
            subst expected
            cases constant with
            | some n =>
              split at fixed
              · next nil =>
                subst words
                exact .bundled one phys fixed
              · contradiction
            | none =>
              simp only [Option.isSome_none,Bool.or_false,Bool.and_eq_true,beq_iff_eq,
                Bool.not_eq_true',decide_eq_true_eq] at chosen
              obtain ⟨⟨⟨ok,size⟩,status⟩,fresh⟩ := chosen
              exact .acquisition one phys ⟨ok,size,fresh⟩ status
          · contradiction
        · exact ordinary hit
      · exact ordinary hit
    · exact ordinary hit

theorem offered_distinct : ((offered fs taken success).map Prod.snd).Nodup := by
  have sorted : (fs.zipIdx.toList.map Prod.snd).Nodup := by
    rw [Array.toList_zipIdx,List.zipIdx_map_snd]
    exact List.nodup_range' _
  exact List.pairwise_map.mpr ((List.pairwise_map.mp sorted).filter _)

private theorem Partition.wordAt (part : Partition rows words held) (slot : i ∈ words) :
    ∃ f, (f,i) ∈ rows ∧ f.ty = .word := by
  induction part with
  | empty => simp at slot
  | word tag rest ih =>
    rcases List.mem_cons.mp slot with rfl | later
    · exact ⟨_,.head _,tag⟩
    · obtain ⟨f,mem,kind⟩ := ih later
      exact ⟨f,.tail _ mem,kind⟩
  | owner _ rest ih =>
    obtain ⟨f,mem,kind⟩ := ih slot
    exact ⟨f,.tail _ mem,kind⟩

private theorem Projection.complete (proj : Projection env owners sig success ts words held edge) :
    edge.outputs.toList.Perm (words ++ held.map Prod.fst) ∨
    ∃ status i, words = [status] ∧ edge.outputs = #[i] ∧ Opens env sig success ts ∧
      (status::edge.outputs.toList).Perm (words ++ held.map Prod.fst) := by
  cases proj with
  | ordinary p => exact .inl p.covers
  | scalar _ | bundled _ _ _ => left; rfl
  | acquisition _ _ opens bound =>
    cases words with
    | nil => left; rfl
    | cons w rest =>
      have nil : rest = [] := by simpa using bound
      subst rest
      exact .inr ⟨w,_,rfl,rfl,opens,.refl _⟩

/-- Each eligible slot occurs once, with one exemption for a status
    word when acquiring a single resource without resource inputs. -/
theorem custody (hit : ownerEdge env owners sig plan taken success ts = .ok edge) :
    let offeredSlots := (offered plan.formals taken success).map Prod.snd
    edge.outputs.toList.Nodup ∧
      (edge.outputs.toList.Perm offeredSlots ∨
        ∃ status i f, Opens env sig success ts ∧ edge.outputs = #[i] ∧
          Eligible plan.formals taken success f status ∧ f.ty = .word ∧
          (status::edge.outputs.toList).Perm offeredSlots) := by
  generalize split : splitSlots plan.formals taken success = outs
  obtain ⟨words,held⟩ := outs
  have part := partition split
  rcases (projected split hit).complete with all | ⟨status,i,rfl,single,opens,all⟩
  · have perm := all.trans part.covers
    exact ⟨perm.nodup_iff.mpr offered_distinct,.inl perm⟩
  · have perm := all.trans part.covers
    obtain ⟨f,mem,tag⟩ := part.wordAt (List.mem_singleton.mpr rfl)
    exact ⟨by simp [single],.inr ⟨_,i,f,opens,single,offered_iff.mp mem,tag,perm⟩⟩

end ViveProofs.Surface.ProviderOutputs
