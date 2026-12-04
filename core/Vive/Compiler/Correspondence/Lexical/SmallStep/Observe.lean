-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Tick

/-! An observation can identify an active request before it has a
    response. A completed prefix may cross an arbitrary number of
    nested continuations and loop iterations. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
abbrev Watch (ι ω : Type) := ι → Request → Packet → ω → Prop

inductive Current (watch : Watch ι ω) : {α : Type} → Code ι α → ω → Prop
  | request (observed : watch env name args m) : Current watch (.request env name args k) m
  | enter (here : Current watch c m) : Current watch (.seq c k) m

def Visible (send : Dispatch ι ω) (watch : Watch ι ω) (c : Code ι α) (m : ω) :=
  ∃ next z, Path send c m next z ∧ Current watch next z

namespace Visible

theorem here (h : Current watch c m) : Visible send watch c m := ⟨_,_,.refl,h⟩

theorem prior (path : Path send c m q z) (out : Visible send watch q z) : Visible send watch c m := by
  obtain ⟨_,_,more,seen⟩ := out
  exact ⟨_,_,path.trans more,seen⟩

theorem before (tick : Tick send c m q z) (out : Visible send watch q z) : Visible send watch c m :=
  prior (.cons tick .refl) out

theorem nest (v : Visible send watch c m) : Visible send watch (.seq c k) m := by
  obtain ⟨_,_,p,h⟩ := v
  exact ⟨_,_,p.nest,.enter h⟩

theorem resume (done : Finite send c s v z) (h : Visible send watch (k v) z) : Visible send watch (.seq c k) s :=
  prior done.nest (before .resume h)

end Visible

/-- The local activation observes a request. All preceding requests
    supply one complete response under the given interpretation. -/
inductive Notices (supply : Responses ι ω) (watch : Watch ι ω) : {α : Type} → Code ι α → ω → Prop where
  | here (h : watch env req args m) : Notices supply watch (.request env req args k) m
  | reply (ans : supply env ⟨req,args,v⟩ m z) (rest : Notices supply watch (k v) z) :
      Notices supply watch (.request env req args k) m
  | first (h : Notices supply watch c m) : Notices supply watch (.seq c k) m
  | next (run : Run supply c m v z) (rest : Notices supply watch (k v) z) : Notices supply watch (.seq c k) m
  | body (h : Notices supply watch (f x) m) : Notices supply watch (.loop f x) m
  | again (done : Run supply (f x) m (.inl y) z) (rest : Notices supply watch (.loop f y) z) :
      Notices supply watch (.loop f x) m

namespace Notices

@[simp] theorem done : ¬ Notices supply watch (.done v) m := by intro h; cases h

theorem seq : Notices supply watch (.seq a k) s ↔ Notices supply watch a s ∨
    ∃ v z, Run supply a s v z ∧ Notices supply watch (k v) z := by
  constructor
  · intro h
    cases h with
    | first v => exact .inl v
    | next r v => exact .inr ⟨_,_,r,v⟩
  · rintro (v|⟨_,_,r,v⟩)
    · exact .first v
    · exact .next r v

theorem current (v : Current watch c m) : Notices supply watch c m := by
  induction v with
  | request h => exact .here h
  | enter _ ih => exact .first ih

theorem mono (incl : ∀ i n xs w, a i n xs w → b i n xs w) (h : Notices supply a c m) : Notices supply b c m := by
  induction h with
  | here v => exact .here (incl _ _ _ _ v)
  | reply r _ ih => exact .reply r ih
  | first _ ih => exact .first ih
  | next r _ ih => exact .next r ih
  | body _ ih => exact .body ih
  | again r _ ih => exact .again r ih

private theorem folded {f : β → Code ι (β ⊕ α)} (step : Notices supply watch ((f x).seq (Code.resume f)) m) :
    Notices supply watch (.loop f x) m := by
  rcases seq.mp step with h|⟨y|out,_,r,h⟩
  · exact .body h
  · exact .again r h
  · cases h

def Child (send : Dispatch ι ω) (supply : Responses ι ω) (watch : Watch ι ω) : Watch ι ω :=
  fun i n xs w => ∃ c z, send i n xs w c z ∧ Notices supply watch c z

theorem back {send : Dispatch ι ω} (match_ : Answers send supply)
    (sub : ∀ i n args s, watch i n args s → out i n args s)
    (issued : ∀ i n args s, Child send supply watch i n args s → out i n args s)
    (tick : Tick send c x d y) (seen : Notices supply watch d y) : Notices supply out c x := by
  induction tick with
  | request start =>
    rcases seq.mp seen with child|⟨_,_,done,next⟩
    · exact .here (issued _ _ _ _ ⟨_,_,start,child⟩)
    · exact .reply (match_ start done) (mono sub next)
  | enter step rec =>
    rcases seq.mp seen with child|⟨_,_,run,rest⟩
    · exact .first (rec child)
    · exact .next (Tick.back (send := send) (reply := supply) match_ step run) (mono sub rest)
  | resume => exact .next .done (mono sub seen)
  | loop => exact folded (mono sub seen)

theorem visible {send : Dispatch ι ω} (ready : Satisfies send supply)
    (hit : ∀ {i req xs s α} {k : Option Packet → Code ι α}, target i req xs s → Visible send watch (.request i req xs k) s)
    (seen : Notices supply target c x) : Visible send watch c x := by
  induction seen with
  | here v => exact hit v
  | reply r _ ih =>
    obtain ⟨_,_,open_,done⟩ := ready r
    exact Visible.before (.request open_) (Visible.resume done ih)
  | first _ ih => exact ih.nest
  | next r _ ih => exact Visible.resume (Run.finite ready r) ih
  | body _ ih => exact Visible.before .loop ih.nest
  | again r _ ih => exact Visible.before .loop (Visible.resume (Run.finite ready r) ih)

end Notices

end SmallStep

end Vive.Compiler.Correspondence.Lexical
