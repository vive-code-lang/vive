-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Capture.Origins

/-! At each intermediate state a required import has a matching
    published unit or a pending open. The final state has no pending
    opens, yielding a resolved edge for every required import. -/
namespace ViveProofs.Parser.Capture
open Vive.Surface (UnitSource)
open Vive.Surface.ModuleGraph.Traversal (ReadState Step initial)

def imported (table : Frames) (u : UnitSource) := imports u.parsed table[u.parsed.name.text]?

structure Extends (s t : ReadState) : Prop where
  units : ∀ u ∈ s.units, u ∈ t.units
  files : ∀ pair ∈ s.fileNames, pair ∈ t.fileNames
  frames : ∀ u ∈ s.units, t.frames[u.parsed.name.text]? = s.frames[u.parsed.name.text]?

theorem Extends.imports (h : Extends s t) (old : u ∈ s.units) : imported t.frames u = imported s.frames u := by
  unfold imported
  rw [h.frames _ old]

theorem Extends.track : Extends s (s.track label path jobs) :=
  ⟨fun _ h => h,fun _ h => Array.mem_push.mpr (.inl h),fun _ _ => rfl⟩

theorem Extends.publish (idx : Index s) (fresh : ¬s.byName.contains u.parsed.name.text) :
    Extends s (s.publish u frame disk jobs) :=
  ⟨fun _ h => Array.mem_push.mpr (.inl h),fun _ h => h,fun _ h => idx.kept fresh h⟩

theorem Extends.trans (h : Extends s t) (k : Extends t z) : Extends s z :=
  ⟨fun u mem => k.units u (h.units u mem),fun f mem => k.files f (h.files f mem),
    fun u mem => (k.frames u (h.units u mem)).trans (h.frames u mem)⟩

theorem Transition.preserves (move : Transition c docs s (.yield t)) (idx : Index s) : Extends s t := by
  cases move with
  | close => exact ⟨fun _ h => h,fun _ h => h,fun _ _ => rfl⟩
  | share => exact .track
  | open_ _ _ _ _ _ load =>
    cases load with
    | parsed _ _ fresh => exact Extends.track.trans (.publish idx.track fresh)

def Answer (files : Array (String × String)) (units : Array UnitSource) : Step → Prop
  | .openFile label _ _ expected => ∃ u ∈ units, (label,u.path) ∈ files ∧ Matches expected u.parsed.name.text
  | .closeFile _ => True

theorem Extends.answer (h : Extends s t) (use_ : Answer s.fileNames s.units job) :
    Answer t.fileNames t.units job := by
  cases job with
  | closeFile => trivial
  | openFile =>
    obtain ⟨u,mem,file,compatible⟩ := use_
    exact ⟨u,h.units u mem,h.files _ file,compatible⟩

def Included (s : ReadState) (job : Step) := Answer s.fileNames s.units job ∨ job ∈ s.pending

theorem Transition.includes (h : Transition c docs s (.yield t)) (idx : Index s) (mem : job ∈ s.pending) :
    Included t job := by
  cases h with
  | close at_ =>
    rw [at_,List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact .inl trivial
    · exact .inr tail
  | share at_ _ _ existing ok =>
    rw [at_,List.mem_cons] at mem
    rcases mem with rfl | tail
    · obtain ⟨haveUnit,path⟩ := idx.source existing
      exact .inl ⟨_,haveUnit,by rw [path]; exact Array.mem_push.mpr (.inr rfl),ok⟩
    · exact .inr tail
  | open_ at_ _ _ _ _ load =>
    cases load with
    | parsed _ compatible =>
      rw [at_,List.mem_cons] at mem
      rcases mem with rfl | tail
      · exact .inl ⟨_,Array.mem_push.mpr (.inr rfl),Array.mem_push.mpr (.inr rfl),compatible⟩
      · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ tail))

def Requested (frames : Frames) (u : UnitSource) (p : Step → Prop) :=
  Unique (imported frames u) ∧ ∀ req ∈ scheduled u.label (imported frames u), p req

private theorem Transition.introduced (h : Transition c docs s (.yield t)) (idx : Index s) (mem : u ∈ t.units) :
    u ∈ s.units ∨ Requested t.frames u (Included t) := by
  cases h with
  | close | share => exact .inl mem
  | @open_ rest label fromFile site expected path text _ _ _ _ _ _ load =>
    cases load with
    | @parsed tree frame read _ fresh unique_ =>
      rcases Array.mem_push.mp mem with old | rfl
      · exact .inl old
      · right
        unfold Requested imported
        let unit := (⟨path,label,text,tree⟩ : UnitSource)
        rw [idx.track.created (u := unit) fresh]
        exact ⟨unique_,fun _ j => .inr (List.mem_append_left _ j)⟩

theorem Reachable.requests (h : Reachable c docs s) : ∀ u ∈ s.units, Requested s.frames u (Included s) := by
  induction h with
  | root => simp [initial]
  | after before move ih =>
    intro u mem
    rcases move.introduced before.index mem with old | requested
    · have keep := move.preserves before.index
      obtain ⟨unique_,done⟩ := ih u old
      unfold Requested
      rw [keep.imports old]
      refine ⟨unique_,fun req job => ?_⟩
      rcases done req job with ok | todo
      · exact .inl (keep.answer ok)
      · exact move.includes before.index todo
    · exact requested

theorem Reachable.resolved (h : Reachable c docs s) (finish : s.pending = []) (member : u ∈ s.units) :
    Requested s.frames u (Answer s.fileNames s.units) := by
  simpa [Requested,Included,finish] using h.requests _ member

end ViveProofs.Parser.Capture
