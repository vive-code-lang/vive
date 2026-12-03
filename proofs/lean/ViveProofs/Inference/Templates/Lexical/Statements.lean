-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Templates.Lexical.Expressions

/-! Public scheme statements must respect binding scopes, readonly
    iteration indices and terminal control flow. A conditional is
    terminal when both arms transfer control. The body of a loop
    gets its own scope and can use loop transfers. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

open Elaboration.Templates (Locals Definitions)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)
open Elaboration.Templates (scopedExpression scopedStatement)

def Annotated (env : TypeEnv) (b : String) : Option Token → Prop
  | none => True
  | some t => Annotation env b t

mutual
  inductive Action (env : TypeEnv) (defs : Definitions) (b : String) : Nat → Locals → Stmt → Locals → Prop where
    | bind (type : Annotated env b ann) (init : VisibleTerm env defs b s.visible e) (fresh : Binds s name z) :
        Action env defs b depth s (.bind name ann e) z
    | assign (known_ : name.text ∈ s.visible) (writable : name.text ∉ s.indices)
        (val : VisibleTerm env defs b s.visible e) : Action env defs b depth s (.assign name e) s
    | ret (val : VisibleTerm env defs b s.visible e) :
        Action env defs b depth s (.ret site (some e)) {s with terminal := true}
    | branch (cond : VisibleTerm env defs b s.visible e) (pos : ScopedBlock env defs b depth s.child yes.toList a)
        (neg : ScopedBlock env defs b depth s.child no.toList h) :
        Action env defs b depth s (.branch e yes no) {s with terminal := a.terminal && h.terminal}
    | loop (cond : VisibleTerm env defs b s.visible e) (body : ScopedBlock env defs b (depth+1) s.child xs.toList z) :
        Action env defs b depth s (.loop e xs) s
    | count (term : VisibleTerm env defs b s.visible e) (body : ScopedBlock env defs b (depth+1) (s.count n) xs.toList z) :
        Action env defs b depth s (.count n e xs) s
    | transfer (nested : 0 < depth) : Action env defs b depth s (.transfer n) {s with terminal := true}

  inductive ScopedBlock (env : TypeEnv) (defs : Definitions) (b : String) : Nat → Locals → List Stmt → Locals → Prop where
    | nil : ScopedBlock env defs b d s [] s
    | cons (live : s.terminal = false) (one : Action env defs b d s st t) (more : ScopedBlock env defs b d t xs z) :
        ScopedBlock env defs b d s (st::xs) z
end

def Reachable (env : TypeEnv) (defs : Definitions) (b : String) (d : Nat) (s : Locals) (st : Stmt) (z : Locals) :=
  s.terminal = false ∧ Action env defs b d s st z

theorem steps (env : TypeEnv) (defs : Definitions) (b : String) (d : Nat) :
    Series (Reachable env defs b d) (ScopedBlock env defs b d) := by
  constructor
  · intro s z
    exact ⟨fun h => by cases h; rfl, fun e => by cases e; exact .nil⟩
  intro s st xs z
  constructor
  · intro h; cases h with | cons l a b => exact ⟨_,⟨l,a⟩,b⟩
  · rintro ⟨_,⟨live,one⟩,more⟩
    exact .cons live one more

local macro "excluded" : tactic => `(tactic| (
  constructor
  · intro h; cases h
  · intro h; cases h))

private theorem ignored {act : Except String α} {tail : Except String β} :
    (discard act >>= fun _ => tail) = (act >>= fun _ => tail) := by cases act <;> rfl

theorem action_iff (env : TypeEnv) (defs : Definitions) (path b : String) (d : Nat) (s : Locals) (st : Stmt) (z : Locals) :
    scopedStatement env defs path b d s st = .ok z ↔ Reachable env defs b d s st z := by
  have sub (ls : Array Stmt) (depth : Nat) (lt : sizeOf ls < sizeOf st) (initial final) :
      ls.foldlM (scopedStatement env defs path b depth) initial = .ok final ↔
        ScopedBlock env defs b depth initial ls.toList final :=
    (steps env defs b depth).array (fun t x mem u => action_iff env defs path b depth t x u) initial final
  unfold scopedStatement Reachable
  cases done_ : s.terminal with
  | true => simp [failAt, Bind.bind, Except.bind]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and, pure_bind]
    cases st with
    | bind name ann init =>
      cases ann <;> simp only [unit_bind,pure_ok,annotation_iff,visible_iff,introduces,true_and]
      · constructor
        · exact fun h => .bind True.intro h.1 h.2
        · intro h; cases h; constructor <;> assumption
      · constructor
        · exact fun h => .bind h.1 h.2.1 h.2.2
        · intro h; cases h; exact ⟨by assumption,by assumption,by assumption⟩
    | assign n e =>
      have claim : Action env defs b d s (.assign n e) z ↔ n.text ∈ s.visible ∧ n.text ∉ s.indices ∧
          VisibleTerm env defs b s.visible e ∧ s = z := by
        constructor
        · intro h; cases h with | assign known_ edit term => exact ⟨known_,edit,term,rfl⟩
        · rintro ⟨known_,edit,term,rfl⟩
          exact .assign known_ edit term
      rw [claim]
      simp only [← Std.HashSet.mem_iff_contains]
      split <;> try split
      all_goals simp only [unit_bind, pure_ok, visible_iff, failAt, reduceCtorEq, *] <;> simp_all
    | ret site opt =>
      cases opt with
      | none => excluded
      | some e =>
        simp only [unit_bind,visible_iff,pure_ok,true_and]
        exact ⟨fun ⟨h,eq⟩ => eq ▸ .ret h, fun h => by cases h; exact ⟨by assumption,rfl⟩⟩
    | branch e yes no =>
      have y := sub yes d (by simp; omega)
      have n := sub no d (by simp; omega)
      simp only [bind_ok,visible_iff,pure_ok,y,n]
      constructor
      · rintro ⟨_,term,_,a,_,h,rfl⟩
        exact .branch ((visible_iff ..).mp term) a h
      · intro h; cases h with
        | branch term a h => exact ⟨(),(visible_iff ..).mpr term,_,a,_,h,rfl⟩
    | loop e xs | count _ e xs =>
      have a := sub xs (d+1) (by simp; omega)
      simp only [ignored,bind_ok,pure_ok,a]
      constructor
      · rintro ⟨_,term,_,body,rfl⟩
        have val := (visible_iff ..).mp term
        constructor <;> assumption
      · intro h; cases h
        exact ⟨(),(visible_iff ..).mpr (by assumption),_,by assumption,rfl⟩
    | transfer n =>
      by_cases outer : d = 0
      · simp [outer, failAt, Bind.bind, Except.bind, Functor.map, Except.map]
        intro h; cases h; omega
      · simp only [beq_iff_eq,outer,↓reduceIte,pure_bind,pure_ok]
        constructor
        · rintro rfl; exact .transfer (by omega)
        · intro h; cases h; rfl
    | _ => excluded
termination_by sizeOf st
decreasing_by exact Nat.lt_trans (Array.sizeOf_lt_of_mem mem) lt

theorem block_scoped (env : TypeEnv) (defs : Definitions) (path b : String) (d : Nat)
    (s : Locals) (xs : Array Stmt) (z : Locals) :
    xs.foldlM (scopedStatement env defs path b d) s = .ok z ↔ ScopedBlock env defs b d s xs.toList z :=
  (steps env defs b d).array (fun t x _ u => action_iff env defs path b d t x u) s z

end ViveProofs.Inference.Templates.Lexical
