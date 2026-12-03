-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Computation
import Vive.Compiler.Correspondence.Regions.Interpretation

/-! Executable lexical control with explicit continuations. A loop holds
    its current iteration state and body. A request carries the
    activation that supplies the lexical name and incoming views. -/
namespace Vive.Compiler.Correspondence.Lexical
namespace SmallStep
inductive Code (ι : Type) : Type → Type 1 where
  | done (value : α) : Code ι α
  | blocked : Code ι α
  | request (env : ι) (name : Request) (args : Packet) (rest : Option Packet → Code ι α) : Code ι α
  | seq (first : Code ι β) (rest : β → Code ι α) : Code ι α
  | loop (step : β → Code ι (β ⊕ α)) (state : β) : Code ι α

namespace Code

def resume (f : β → Code ι (β ⊕ α)) := Sum.elim (loop f) done

def compute (env : ι) : Computation α → Code ι α
  | .done v => .done v
  | .early _ => .blocked
  | .ask name args next => .request env name args (fun x => compute env (next x))

end Code

abbrev Responses (ι ω : Type) := ι → Region.Meaning Event ω

/-- Run one control expression with complete replies at each request. -/
inductive Run (supply : Responses ι ω) : {α : Type} → Code ι α → ω → α → ω → Prop where
  | done : Run supply (.done x) s x s
  | send (answer : supply env ⟨name,args,v⟩ s u) (next : Run supply (k v) u x z) :
      Run supply (.request env name args k) s x z
  | seq (head : Run supply a s v u) (tail : Run supply (k v) u x z) :
      Run supply (.seq a k) s x z
  | stop (last : Run supply (body x) s (.inr v) z) : Run supply (.loop body x) s v z
  | more (first : Run supply (body x) s (.inl y) u) (rest : Run supply (.loop body y) u v z) :
      Run supply (.loop body x) s v z

namespace Run

@[simp] theorem value : Run supply (.done x) s v z ↔ x = v ∧ s = z := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact .done

theorem seq_iff : Run supply (.seq t k) s v z ↔ ∃ y u, Run supply t s y u ∧ Run supply (k y) u v z := by
  constructor
  · intro run
    cases run with
    | seq x y => exact ⟨_,_,x,y⟩
  · rintro ⟨_,_,x,y⟩
    exact .seq x y

theorem resume (body : β → Code ι (β ⊕ α)) (run : Run supply ((body x).seq (Code.resume body)) s v z) :
    Run supply (.loop body x) s v z := by
  obtain ⟨y|out,_,first,last⟩ := seq_iff.mp run
  · exact .more first last
  · obtain ⟨rfl,rfl⟩ := value.mp last
    exact .stop first

theorem compute {m : Computation α} :
    Run supply (.compute env m) s v z ↔ ∃ log, m.Run log v ∧ Region.Trace (supply env) s log z := by
  induction m generalizing s with
  | done x =>
    constructor
    · intro h; cases h; exact ⟨[],.done,.nil⟩
    · rintro ⟨_,h,l⟩; cases h; cases l; exact .done
  | early _ =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | ask _ _ _ ih =>
    constructor
    · intro h
      cases h with
      | send reply next =>
        obtain ⟨_,h,l⟩ := (ih _).mp next
        exact ⟨_,.ask h,.cons reply l⟩
    · rintro ⟨_,h,l⟩
      cases h with
      | ask h =>
        cases l with
        | cons x y => exact .send x ((ih _).mpr ⟨_,h,y⟩)

end Run

end SmallStep

end Vive.Compiler.Correspondence.Lexical
