-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SmallStep.Code

/-! One lexical transition enters a child request, consumes a complete
    response, unfolds a loop, or resumes a saved continuation.
    A blocked command has no outgoing transition. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
abbrev Dispatch (ι ω : Type) := ι → Request → Packet → ω → Code ι (Option Packet) → ω → Prop

inductive Tick (send : Dispatch ι ω) : {α : Type} → Code ι α → ω → Code ι α → ω → Prop where
  | request (open_ : send env n args s child z) : Tick send (.request env n args next) s (.seq child next) z
  | enter (step : Tick send code s code' z) : Tick send (.seq code next) s (.seq code' next) z
  | resume : Tick send (.seq (.done y) next) s (next y) s
  | loop : Tick send (.loop body x) s (.seq (body x) (Code.resume body)) s

inductive Path (send : Dispatch ι ω) : {α : Type} → Code ι α → ω → Code ι α → ω → Prop where
  | refl : Path send c s c s
  | cons (head : Tick send c s y u) (rest : Path send y u b z) : Path send c s b z

namespace Path

theorem trans (a : Path h c s next u) (b : Path h next u final z) : Path h c s final z := by
  induction a with
  | refl => exact b
  | cons first _ ih => exact .cons first (ih b)

theorem nest (a : Path h c s c' u) : Path h (.seq c k) s (.seq c' k) u := by
  induction a with
  | refl => exact .refl
  | cons first _ ih => exact .cons (.enter first) ih

end Path

abbrev Finite (h : Dispatch ι ω) (c : Code ι α) (s : ω) (out : α) := Path h c s (.done out)

theorem Finite.seq (a : Finite h c s v u) (b : Finite h (k v) u w z) : Finite h (.seq c k) s w z :=
  a.nest.trans (.cons .resume b)

def Satisfies (send : Dispatch ι ω) (supply : Responses ι ω) :=
  ∀ {env name args v a b}, supply env ⟨name,args,v⟩ a b → ∃ child m, send env name args a child m ∧ Finite send child m v b

theorem Run.finite {send : Dispatch ι ω} (ready : Satisfies send supply) (run : Run supply code s v z) : Finite send code s v z := by
  induction run with
  | done => exact .refl
  | send h _ ih =>
    obtain ⟨_,_,start,child⟩ := ready h
    exact .cons (.request start) (child.seq ih)
  | seq _ _ ih it => exact ih.seq it
  | stop _ ih => exact .cons .loop (ih.seq .refl)
  | more _ _ ih it => exact .cons .loop (ih.seq it)

def Answers (send : Dispatch ι ω) (supply : Responses ι ω) :=
  ∀ {env name args a child m v z}, send env name args a child m → Run supply child m v z → supply env ⟨name,args,v⟩ a z

theorem Tick.back (valid : Answers send reply) (t : Tick send first s next u) :
    ∀ {out after_}, Run reply next u out after_ → Run reply first s out after_ := by
  induction t with
  | request ask =>
    intro _ _ ran
    obtain ⟨_,_,body,rest⟩ := Run.seq_iff.mp ran
    exact .send (valid ask body) rest
  | enter _ ih =>
    intro _ _ ran
    obtain ⟨_,_,body,rest⟩ := Run.seq_iff.mp ran
    exact .seq (ih body) rest
  | resume => exact fun ran => .seq .done ran
  | loop => exact fun ran => Run.resume _ ran

theorem Path.back (law : Answers send reply) (run : Path send a s b u) (last : Run reply b u out final) :
    Run reply a s out final := by
  induction run with
  | refl => exact last
  | cons h _ ih => exact h.back law (ih last)

theorem Finite.run (law : Answers send reply) (run : Finite send c s out final) : Run reply c s out final :=
  Path.back law run .done

end SmallStep

end Vive.Compiler.Correspondence.Lexical
