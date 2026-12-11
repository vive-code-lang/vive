-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Analysis.Postorder

namespace Vive.Analysis.Postorder

/-- Visit siblings from left to right. A vertex first seen on an
    ancestor path marks a cycle. Each fresh vertex is emitted after
    its entire subtree and before its remaining siblings. -/
inductive Visit {α : Type} (next : α → Except String (List α)) :
    List α → List α → List α → Bool → List α → Bool → Prop where
  | finish : Visit next path [] done c done c
  | reuse (known : x ∈ done) (tail : Visit next path todo done c out d) :
      Visit next path (x::todo) done c out d
  | cycle (waiting : x ∉ done) (ancestor : x ∈ path) (tail : Visit next path todo done true out d) :
      Visit next path (x::todo) done c out d
  | expand (fresh : x ∉ done) (different : x ∉ path) (lookup : next x = .ok children)
      (subtree : Visit next (x::path) children done c mid e) (tail : Visit next path todo (mid++[x]) e out d) :
      Visit next path (x::todo) done c out d

variable {α : Type} {next : α → Except String (List α)}

private abbrev Frames (α : Type) := List (α × List α)
private abbrev keys (stack : Frames α) := stack.map Prod.fst

private inductive Resume (next : α → Except String (List α)) : Frames α → List α → Bool → List α → Bool → Prop where
  | end_ : Resume next [] done c done c
  | outer (siblings : Visit next (keys stack) todo (done++[x]) c mid e) (rest : Resume next stack mid e out d) :
      Resume next ((x,todo)::stack) done c out d

variable [BEq α] [Hashable α] [LawfulBEq α]

private structure State (path : List α) (done : Array α) (finished active : Std.HashSet α) : Prop where
  distinct : path.Nodup
  emitted (x) : finished.contains x ↔ x ∈ done.toList
  ancestor (x) : active.contains x ↔ x ∈ path

omit [LawfulBEq α] in
private theorem State.empty : State ([] : List α) #[] {} {} := ⟨by simp,by simp,by simp⟩

private theorem State.opened {x : α} (s : State path done f a) (fresh : x ∉ path) :
    State (x::path) done f (a.insert x) := by
  refine ⟨List.nodup_cons.mpr ⟨fresh,s.distinct⟩,s.emitted,?_⟩
  intro y
  by_cases eq : y = x
  · subst y; simp
  · simp [Std.HashSet.contains_insert,s.ancestor,eq,Ne.symm eq]

private theorem State.closed {x : α} (s : State (x::path) done f a) :
    State path (done.push x) (f.insert x) (a.erase x) := by
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp s.distinct
  refine ⟨nd,?_,?_⟩
  · intro y
    by_cases eq : y = x
    · subst y; simp
    · simp [Std.HashSet.contains_insert,s.emitted,eq,Ne.symm eq]
  · intro y
    by_cases eq : y = x
    · subst y; simp [fresh]
    · simp [Std.HashSet.contains_erase,s.ancestor,eq,Ne.symm eq]

private def Reads (next : α → Except String (List α)) (work : List α) (stack : Frames α)
    (f a : Std.HashSet α) (acc : Array α) (c : Bool) (r : Except String (List α × Bool)) :=
  ∀ out d, State (keys stack) acc f a → r = .ok (out,d) →
    ∃ mid e, Visit next (keys stack) work acc.toList c mid e ∧ Resume next stack mid e out d

private theorem reads (ran : walk next work stack f a acc c = some r) : Reads next work stack f a acc c r := by
  apply walk.partial_correctness next (Reads next) ?_ _ _ _ _ _ _ _ ran
  intro more ih work stack f a acc c r hit out d prior eq
  subst r
  cases work with
  | nil =>
    cases stack with
    | nil => cases hit; exact ⟨_,_,.finish,.end_⟩
    | cons frame rest =>
      cases frame
      obtain ⟨mid,e,siblings,tail⟩ := ih _ _ _ _ _ _ _ hit _ _ prior.closed rfl
      simp at siblings
      exact ⟨_,_,.finish,.outer siblings tail⟩
  | cons x todo =>
    dsimp only at hit
    split at hit
    · rename_i known
      obtain ⟨mid,e,siblings,tail⟩ := ih _ _ _ _ _ _ _ hit _ _ prior rfl
      exact ⟨mid,e,.reuse ((prior.emitted x).mp known) siblings,tail⟩
    · rename_i new_
      have fresh := mt (prior.emitted x).mpr new_
      split at hit
      · rename_i loop
        obtain ⟨mid,e,siblings,tail⟩ := ih _ _ _ _ _ _ _ hit _ _ prior rfl
        exact ⟨mid,e,.cycle fresh ((prior.ancestor x).mp loop) siblings,tail⟩
      · rename_i outside
        have unique := mt (prior.ancestor x).mpr outside
        split at hit
        · rename_i children lookup
          obtain ⟨mid,e,subtree,rest⟩ := ih _ _ _ _ _ _ _ hit _ _ (prior.opened unique) rfl
          cases rest with
          | outer siblings tail =>
            exact ⟨_,_,.expand fresh unique lookup subtree siblings,tail⟩
        · cases hit

theorem ofRoots_visit (ran : ofRoots roots next = .ok (out,d)) : Visit next [] roots [] false out d := by
  unfold ofRoots at ran
  cases hit : walk next roots [] {} {} #[] false with
  | none => simp [hit] at ran
  | some r =>
    obtain ⟨_,_,v,rest⟩ := reads hit _ _ State.empty (by simpa [hit] using ran)
    cases rest
    exact v

private theorem Visit.continue_ (v : Visit next path pending done c out d) :
    ∀ stack, keys stack = path → ∀ f a acc, State path acc f a → acc.toList = done →
      (∀ f' a' end_, State path end_ f' a' → end_.toList = out → walk next [] stack f' a' end_ d = answer) →
      walk next pending stack f a acc c = answer := by
  induction v with
  | finish => exact fun _ _ _ _ _ state hs k => k _ _ _ state hs
  | reuse known _ ih =>
    intro stack keys_ f a acc state hs k
    rw [walk,if_pos ((state.emitted _).mpr (hs.symm ▸ known))]
    exact ih stack keys_ _ _ _ state hs k
  | cycle fresh member _ ih =>
    intro stack keys_ f a acc state hs k
    rw [walk,if_neg (mt (state.emitted _).mp (hs.symm ▸ fresh)),if_pos ((state.ancestor _).mpr member)]
    exact ih stack keys_ _ _ _ state hs k
  | expand fresh outside lookup _ _ child sibling =>
    intro stack keys_ f a acc state hs k
    rw [walk,if_neg (mt (state.emitted _).mp (hs.symm ▸ fresh)),if_neg (mt (state.ancestor _).mp outside)]
    simp only [lookup]
    apply child _ (congrArg _ keys_) _ _ _ (state.opened outside) hs
    intro used waiting emitted progress hm
    rw [walk]
    exact sibling stack keys_ _ _ _ progress.closed (by rw [Array.push_toList,hm]) k

theorem ofRoots_iff : ofRoots roots next = .ok (out,d) ↔ Visit next [] roots [] false out d := by
  refine ⟨ofRoots_visit,fun v => ?_⟩
  have run : walk next roots [] {} {} #[] false = some (.ok (out,d)) :=
    v.continue_ [] rfl _ _ _ State.empty rfl fun _ _ _ _ h => by rw [walk,h]
  simp [ofRoots,run]

end Vive.Analysis.Postorder
