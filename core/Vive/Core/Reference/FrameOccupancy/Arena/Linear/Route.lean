-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Rights
import Vive.Core.Reference.FrameOccupancy.Arena.Linear.Check

namespace Vive.Core.Reference.Ownership.Arena.Linear
open FrameOccupancy.Composition (Inputs Outputs)

def NoLocals (d : Proc) (s : Slots) := ∀ i ∈ registers d, d.args.length ≤ i → s[i]! = none

theorem Local.entry (h : Local rs q.decl) (typed : Inputs rs q.decl args) :
    NoLocals q.decl (entrySlots q args) := by
  intro i member past
  have valid := (h i member past).1
  cases pos : q.decl.locals[i - q.decl.args.length]?
  · simp [pos] at valid
  rename_i slot
  have source : slot.byteSource = none := by simpa [pos,Option.isNone_iff_eq_none] using valid
  rw [CallInventory.value_eq_join,entrySlots,Array.getElem?_append_right (typed.arity.symm ▸ past),
    Array.getElem?_map,List.getElem?_toArray,typed.arity,pos]
  change (slot.byteSource.bind (initialView args)).map Value.byteView = none
  simp [source]

theorem Local.exit (h : Local rs d) (ret : Outputs rs d args ok slots) : NoLocals d slots := by
  intro i member past
  have ready := ret.slot i
  obtain ⟨_,yes,no⟩ := h i member past
  cases ok <;> first | rw [no] at ready; exact ready | rw [yes] at ready; exact ready

theorem omitZero (ids : List Nat) (f : Nat → Nat) (keep : Nat → Bool)
    (zeros : ∀ j ∈ ids, keep j = false → f j = 0) : weight f ids = weight f (ids.filter keep) := by
  induction ids with
  | nil => rfl
  | cons j rest ih =>
    have first := zeros j (.head _)
    have later := ih (fun i h => zeros i (.tail _ h))
    cases take : keep j <;> simp [List.filter_cons,take,later,first]

theorem NoLocals.params (free : NoLocals d s) (a k) :
    count d s a k = weight (localCount d s a k) (arguments d) := by
  apply omitZero
  intro i member past
  simp [localCount,free _ member (by simpa using past)]

theorem NoLocals.zero (free : NoLocals d s) (formal : arguments d = []) : count d s = nothing := by
  funext a k; simp [free.params,formal,nothing]

private theorem parkedCount (d : Proc) (s : Slots) (xs : List Nat) (a k) :
    count d (moveArgs s xs) a k = weight (localCount d s a k) (outside d xs) := by
  change weight _ _ = _
  rw [omitZero (registers d) _ (fun j => !xs.contains j) (by
    intro i _ passed
    have hit : i ∈ xs := by simpa using passed
    simp [localCount,move_at,hit])]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i member
  have away : i ∉ xs := by simpa using (List.mem_filter.mp member).2
  simp [localCount,move_at,away]

private theorem Route.split (h : Route names d child xs ws) (ready : NoLocals child body)
    (match_ : ∀ j ∈ arguments child, whole[xs[j]!]! = body[j]!)
    (keep : ∀ i ∉ xs, whole[i]! = before[i]!) :
    count d whole = plus (count d (moveArgs before xs)) (count child body) := by
  funext a k
  simp only [plus,parkedCount,ready.params]
  rw [count,weight.perm _ h.2.1,weight.append]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro i hit
    have away : i ∉ xs := by simpa using (List.mem_filter.mp hit).2
    rw [localCount,localCount,keep i away]
  · simp only [placed,weight,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hit
    simp only [Function.comp_apply,localCount,(h.2.2.2 i hit).2,match_ i hit]

theorem Route.plain (h : Route names d child xs ws) (member : j ∈ arguments child)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) :
    parents = [] ∧ actual = (xs.map fun i => s[i]!).toArray := by
  have empty_ := h.2.2.1 (fun bad => by simp [bad] at member)
  rw [List.isEmpty_iff.mp empty_,prepare_empty] at prepared
  cases prepared
  exact ⟨rfl,rfl⟩

theorem Route.entered (h : Route names d q.decl xs ws)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) (free : NoLocals q.decl (entrySlots q actual)) :
    count d s = plus (count d (moveArgs s xs)) (count q.decl (entrySlots q actual)) := by
  apply h.split free _ (fun _ _ => rfl)
  intro j member
  obtain ⟨_,rfl⟩ := h.plain member prepared
  have present := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (h.2.2.2 j member).1).1
  have inside := (List.getElem?_eq_some_iff.mp present).1
  rw [CallInventory.value_eq_join (entrySlots q _),entrySlots,Array.getElem?_append_left (by simpa using inside),List.getElem?_toArray,List.getElem?_map,present]
  rfl

theorem Route.installed {parked_ returned : Slots} (h : Route names d child xs ws) (member : j ∈ arguments child)
    (width : parked_.size = d.slots.length) :
    (restoreArgs parked_ xs returned)[xs[j]!]! = returned[j]! := by
  obtain ⟨at_,last⟩ := Bool.and_eq_true_iff.mp (h.2.2.2 j member).1
  have pos := beq_iff_eq.mp at_
  obtain ⟨bound,hit⟩ := List.getElem?_eq_some_iff.mp pos
  have mapped := h.2.1.mem_iff.mpr (List.mem_append_right _ (List.mem_map_of_mem (f := fun k => xs[k]!) member))
  have inside : xs[j]! < parked_.size := width.symm ▸ List.mem_range.mp (List.mem_filter.mp mapped).1
  have parts : xs.take j ++ xs[j]! :: xs.drop (j+1) = xs := by
    rw [← hit,←List.drop_eq_getElem_cons bound,List.take_append_drop]
  have seen := Range.restore_last_actual parked_ returned (xs.take j) (xs.drop (j+1)) xs[j]! inside (by simpa using last)
  rw [parts,List.length_take,Nat.min_eq_left (Nat.le_of_lt bound)] at seen
  rw [CallInventory.value_eq_join,seen]; rfl

theorem Route.returned (h : Route names d child xs ws) (width : s.size = d.slots.length)
    (prepared : prepareCall s xs ws = .ok (some (actual,parents))) (free : NoLocals child body) :
    count d (restoreArgs (moveArgs s xs) xs (restoreParents parents body)) =
      plus (count d (moveArgs s xs)) (count child body) := by
  apply h.split free
  · intro j member
    rw [(h.plain member prepared).1]
    exact h.installed member (by simpa [moveArgs_size] using width)
  · intro i away
    rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Range.call_other _ _ _ _ away]

theorem Route.parked (h : Route names d child xs ws) (formal : arguments child = []) :
    count d (moveArgs s xs) = count d s := by
  funext a k
  have eq := weight.perm (localCount d s a k) h.2.1
  rw [parkedCount,count]
  simpa only [placed,formal,List.map_nil,List.append_nil] using eq.symm

private theorem Route.publish (h : Route names d child xs []) (width : s.size = d.slots.length)
    (vacant_ : ∀ i ∈ xs, s[i]! = none) (free : NoLocals child body) :
    count d (restoreArgs s xs body) = plus (count d s) (count child body) := by
  have clear : count d (moveArgs s xs) = count d s := unchanged (fun i _ => by
    rw [move_at]; split <;> first | exact (vacant_ _ (by assumption)).symm | rfl)
  rw [← clear]
  apply h.split free (fun _ member => h.installed member width)
  intro i outside
  rw [CallInventory.value_eq_join,CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ outside]

theorem launch {fork : Parallel.Site} (l : Route names d lp.decl fork.left.slots [])
    (r : Route names d rp.decl fork.right.slots [])
    (lf : NoLocals lp.decl (entrySlots lp (Interleaving.gather s fork.left)))
    (rf : NoLocals rp.decl (entrySlots rp (Interleaving.gather s fork.right))) :
    count d s = plus (count d (moveArgs s (fork.left.slots ++ fork.right.slots)))
      (plus (count lp.decl (entrySlots lp (Interleaving.gather s fork.left)))
        (count rp.decl (entrySlots rp (Interleaving.gather s fork.right)))) := by
  have match_ : Interleaving.gather (moveArgs s fork.left.slots) fork.right = Interleaving.gather s fork.right := by
    unfold Interleaving.gather
    apply congrArg List.toArray
    apply List.map_congr_left
    intro i hit
    have away : i ∉ fork.left.slots := fun h => (List.pairwise_append.mp fork.separate).2.2 _ h _ hit rfl
    simp [move_at,away]
  have take := l.entered (prepare_empty _ _) lf
  rw [←match_] at rf
  have second := r.entered (prepare_empty (moveArgs s fork.left.slots) _) rf
  unfold Interleaving.gather at match_
  rw [match_] at second
  rw [take,second]
  funext a k
  simp only [plus,Interleaving.gather,moveArgs,List.foldl_append]
  omega

theorem joined {fork : Parallel.Site} (l : Route names d lp fork.left.slots [])
    (r : Route names d rp fork.right.slots []) (lf : NoLocals lp xs) (rf : NoLocals rp ys)
    (width : s.size = d.slots.length) :
    let saved := moveArgs s (fork.left.slots ++ fork.right.slots)
    count d (restoreArgs (restoreArgs saved fork.left.slots xs) fork.right.slots ys) =
      plus (count d saved) (plus (count lp xs) (count rp ys)) := by
  let saved := moveArgs s (fork.left.slots ++ fork.right.slots)
  have size : saved.size = d.slots.length := (moveArgs_size _ _).trans width
  have cleared {i : Nat} (h : i ∈ fork.left.slots ++ fork.right.slots) : saved[i]! = none := by
    simp only [saved,move_at,h,if_true]
  have left := l.publish size (fun _ hit => cleared (List.mem_append_left _ hit)) lf
  have right := r.publish (s := restoreArgs saved fork.left.slots xs) ((restoreArgs_size _ _ _).trans size) (fun i hit => by
    have away : i ∉ fork.left.slots := fun h => (List.pairwise_append.mp fork.separate).2.2 _ h _ hit rfl
    rw [CallInventory.value_eq_join,Range.restore_unpassed _ _ _ _ away,←CallInventory.value_eq_join]
    exact cleared (List.mem_append_right _ hit)) rf
  change count d (restoreArgs (restoreArgs saved _ _) _ _) = plus (count d saved) _
  rw [right,left]
  funext a k; unfold plus; omega

end Vive.Core.Reference.Ownership.Arena.Linear
