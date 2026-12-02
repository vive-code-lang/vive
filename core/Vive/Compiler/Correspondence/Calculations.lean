-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Order
import Vive.Compiler.Correspondence.Expression

/-! A word expression can occur under arbitrary control flow. Compare its
    token, operands and mode with the local sequence of typed commands.
    The first failed guard resumes the enclosing refusal continuation. -/
namespace Vive.Compiler.Correspondence.Frame
open Core Reference

def inputs (size : Nat) : Shape := (Array.range size).map (.value 0 ·)

private theorem values (s : Slots) : Models #[s] (inputs s.size) s := by
  refine ⟨by simp [inputs],fun i => ?_⟩
  by_cases in_ : i < s.size
  · simp [inputs,Symbol.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,in_]
  · have left : (inputs s.size)[i]? = none := Array.getElem?_eq_none (by simpa [inputs] using Nat.le_of_not_gt in_)
    have right : s[i]? = none := Array.getElem?_eq_none (Nat.le_of_not_gt in_)
    simp [Symbol.get,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,left,right]
    rfl

abbrev Fetch := Nat → Option Instr

variable {read : Fetch} {use : WordUse} {env : Env}

inductive Span (read : Fetch) (use : WordUse) : Nat → Nat → Nat → Shape → Meaning → Prop where
  | done (atEnd : pc = use.stop) : Span read use 0 pc t s ⟨[],s[use.result]!⟩
  | set (here : read pc = some (.step (.set dst x) (pc+1) n))
      (tail : Span read use k (pc+1) t (s.set! dst (s.read x)) body) :
      Span read use (k+1) pc t s body
  | binary (here : read pc = some (.step (.bin op dst a b) (pc+1) n))
      (tail : Span read use k (pc+1) (t+1) (s.set! dst (.value t 0)) body) :
      Span read use (k+1) pc t s (body.prepend (.binary op (s.read a) (s.read b)))
  | test (here : read pc = some (.step (.cmp op a b) (pc+1) n)) (exit : use.refusal = some n)
      (tail : Span read use k (pc+1) (t+1) s body) :
      Span read use (k+1) pc t s (body.prepend (.test op (s.read a) (s.read b)))
  | divide (here : read pc = some (.step (.divmod q r a b) (pc+1) n)) (exit : use.refusal = some n)
      (tail : Span read use k (pc+1) (t+1) ((s.set! q (.value t 0)).set! r (.value t 1)) body) :
      Span read use (k+1) pc t s (body.prepend (.divide (s.read a) (s.read b)))

private def deriveSpan (read : Fetch) (use : WordUse) :
    (k pc time : Nat) → (s : Shape) → Result {body // Span read use k pc time s body}
  | 0,pc,_,_ =>
    if here : pc = use.stop then .ok ⟨_,.done here⟩ else .error "wrong arithmetic continuation"
  | k+1,pc,t,s => do
    let advance (y : Nat) : Result (PLift (y = pc+1)) :=
      if h : y = pc+1 then .ok ⟨h⟩ else .error "nonconsecutive arithmetic stages"
    match h : read pc with
    | some (.step (.set dst a) y _) =>
      let step ← advance y
      let rest ← deriveSpan read use k (pc+1) t (s.set! dst (s.read a))
      return ⟨_,.set (by rwa [step.down] at h) rest.property⟩
    | some (.step (.bin _ dst ..) y _) =>
      let step ← advance y
      let rest ← deriveSpan read use k (pc+1) (t+1) (s.set! dst (.value t 0))
      return ⟨_,.binary (by rwa [step.down] at h) rest.property⟩
    | some (.step (.cmp ..) y n) =>
      let step ← advance y
      if exit : use.refusal = some n then
        let rest ← deriveSpan read use k (pc+1) (t+1) s
        return ⟨_,.test (by rwa [step.down] at h) exit rest.property⟩
      else throw "wrong arithmetic guard continuation"
    | some (.step (.divmod q r ..) y n) =>
      let step ← advance y
      if exit : use.refusal = some n then
        let rest ← deriveSpan read use k (pc+1) (t+1) ((s.set! q (.value t 0)).set! r (.value t 1))
        return ⟨_,.divide (by rwa [step.down] at h) exit rest.property⟩
      else throw "wrong division refusal continuation"
    | _ => throw s!"unexpected arithmetic instruction at {pc}"

def WordUse.meaning (use : WordUse) (size : Nat) :=
  Expression.operationMeaning use.operator use.wrapping
    ((inputs size).read use.left) ((inputs size).read use.right) use.framed

def WordUse.Valid (u : WordUse) (read : Fetch) (size : Nat) : Prop :=
  ∃ body, u.meaning size = .ok body ∧ Span read u (u.stop-u.start) u.start 1 (inputs size) body

private def certifyUse (read : Fetch) (size : Nat) (u : WordUse) : Result (PLift (u.Valid read size)) := do
  let actual ← deriveSpan read u (u.stop-u.start) u.start 1 (inputs size)
  match authored : u.meaning size with
  | .error why => throw why
  | .ok expected =>
    if same : expected = actual.val then return ⟨_,authored,same.symm ▸ actual.property⟩
    else throw s!"word operator {u.operator} at {u.start} has different operands, guards or result"

def certifyUses (read : Fetch) (size : Nat) :
    (uses : List WordUse) → Result (PLift (∀ use ∈ uses, use.Valid read size))
  | [] => .ok ⟨by simp⟩
  | u::us => do
    let first ← certifyUse read size u
    let rest ← certifyUses read size us
    return ⟨by simpa using And.intro first.down rest.down⟩

/-- Run the next k primitive effects, stopping on the first refusal. -/
def Attempt (read : Fetch) (policy : RunPolicy) :
    Nat → Nat → Slots → Memory → Bool → Nat → Slots → Memory → Prop
  | 0,pc,s,m,ok,end_,out,final => ok = true ∧ end_ = pc ∧ out = s ∧ final = m
  | k+1,pc,s,m,ok,end_,out,final =>
    ∃ op y n e, read pc = some (.step op y n) ∧ runOp policy s m op = .ok e ∧
      if e.ok then Attempt read policy k y e.slots e.mem ok end_ out final
      else ok = false ∧ end_ = n ∧ out = e.slots ∧ final = e.mem

private theorem Attempt.consume (h : Attempt read policy (k+1) pc s m ok end_ out final)
    (here : read pc = some (.step op y n)) :
    ∃ e, runOp policy s m op = .ok e ∧
      if e.ok then Attempt read policy k y e.slots e.mem ok end_ out final
      else ok = false ∧ end_ = n ∧ out = e.slots ∧ final = e.mem := by
  obtain ⟨_,_,_,e,found,ran,rest⟩ := h
  simp only [here,Option.some.injEq,IR.Instruction.step.injEq] at found
  obtain ⟨rfl,rfl,rfl⟩ := found
  exact ⟨e,ran,rest⟩

def WordUse.continuation (u : WordUse) (ok : Bool) := if ok then some u.stop else u.refusal

theorem Span.sound (expansion : Span read use k pc t shape body)
    (clock : env.size = t) (holds : Models env shape s)
    (ran : Attempt read policy k pc s m ok end_ out final) :
    use.continuation ok = some end_ ∧
    Evaluation p policy body.result body.actions env m ok (if ok then out[use.result]! else none) final := by
  induction expansion generalizing env s m with
  | done end_ =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ran
    exact ⟨by simp [WordUse.continuation,end_],.done (holds.get _)⟩
  | set here _ ih =>
    obtain ⟨e,raw,tail⟩ := ran.consume here
    obtain ⟨w,x,eq⟩ := Result.bind_ok raw
    cases eq
    exact ih clock (holds.put (holds.word x)) tail
  | @binary _ op _ _ _ _ _ _ _ _ here _ ih =>
    obtain ⟨e,raw,tail⟩ := ran.consume here
    obtain ⟨u,x,more⟩ := Result.bind_ok raw
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    cases eq
    have step := Performed.binary (p := p) (policy := policy) (m := m) (op := op) (holds.word x) (holds.word y)
    obtain ⟨finish,eval⟩ := ih (env := env.push #[some (.word (op.eval u v))]) (by simp [clock])
      ((holds.push _).put (by simp [Symbol.get,←clock])) tail
    exact ⟨finish,.next step eval⟩
  | @test _ cmp _ _ _ _ _ _ _ here exit _ ih =>
    obtain ⟨e,raw,tail⟩ := ran.consume here
    obtain ⟨u,x,more⟩ := Result.bind_ok raw
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    cases eq
    have tested := Performed.test (p := p) (policy := policy) (m := m) (cmp := cmp) (holds.word x) (holds.word y)
    cases passed : cmp.eval u v <;> simp [passed] at tail tested
    · obtain ⟨rfl,rfl,_,rfl⟩ := tail
      exact ⟨exit,.refused tested⟩
    · obtain ⟨finish,eval⟩ := ih (by simp [clock]) (holds.push #[]) tail
      exact ⟨finish,.next tested eval⟩
  | divide here exit _ ih =>
    obtain ⟨e,raw,tail⟩ := ran.consume here
    obtain ⟨u,x,more⟩ := Result.bind_ok raw
    obtain ⟨v,y,eq⟩ := Result.bind_ok more
    have divided := Performed.divide (p := p) (policy := policy) (m := m) (holds.word x) (holds.word y)
    dsimp only at eq
    split at eq <;> cases eq
    · rename_i zero
      simp [bne,zero] at divided
      obtain ⟨rfl,rfl,_,rfl⟩ := tail
      exact ⟨exit,.refused divided⟩
    · rename_i nonzero
      simp [bne,nonzero] at divided
      obtain ⟨finish,eval⟩ := ih (env := env.push #[some (.word (u/v)),some (.word (u%v))]) (by simp [clock])
        (((holds.push _).put (by simp [Symbol.get,←clock])).put (by simp [Symbol.get,←clock])) tail
      exact ⟨finish,.next divided eval⟩

theorem WordUse.Valid.run (valid : use.Valid read s.size)
    (ran : Attempt read policy (use.stop-use.start) use.start s m ok end_ out final) :
    ∃ body, use.meaning s.size = .ok body ∧ use.continuation ok = some end_ ∧
    Evaluation p policy body.result body.actions #[s] m ok (if ok then out[use.result]! else none) final := by
  obtain ⟨body,meaning,expansion⟩ := valid
  exact ⟨body,meaning,expansion.sound rfl (values _) ran⟩

end Vive.Compiler.Correspondence.Frame
