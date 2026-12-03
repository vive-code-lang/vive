-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.ValueABI.Results.Frontier
import Vive.Compiler.ValueABI.Results.Invoke
import Vive.ControlFlow

/-! At every supported return the physical slots contain a complete
canonical encoding. The proof is partial correctness for the concrete
worker, quantified over all actual incoming words and machine budgets. -/
namespace Vive.Compiler.ValueABI.Results
open Vive.Core Reference Reference.Machine
variable {q : CheckedProc} {entry : Plan} {s : Site entry}

def Complete (g : Checked) (q : CheckedProc) (shape : Shape) (base pc : Nat) (slots : Slots) :=
  ∀ {pol m fuel final out}, exec g pol fuel ⟨q,pc,slots⟩ [] m = .ok (.returned true out,final) →
    Encoded shape out base

abbrev Produces (g : Checked) (q : CheckedProc) (shape : Shape) (base : Nat) (s : Site entry) :=
  Frontier.At (Complete g q shape base) s

theorem follows (stage : Advances q s nexts) (done : ∀ t ∈ nexts, Produces g q shape base t) :
    Produces g q shape base s := by
  intro w slots known pol m fuel final out ran
  cases fuel with
  | zero => cases ran
  | succ k =>
    obtain ⟨t,hit,slots',z,holds,executes⟩ := stage _ _ known
    rw [exec,executes] at ran
    exact done t hit holds ran

private theorem followed (call : Delegates g q s nexts) (done : ∀ t ∈ nexts, Produces g q shape base t) :
    Produces g q shape base s := by
  intro _ _ known _ _ _ _ _ ran
  obtain ⟨t,member,_,_,_,⟨_,after⟩,body⟩ := call known ran
  exact done t member after body

theorem success (site : q.code[s.pc]? = some (.ret true)) (declared : shape.valid)
    (ok : proves s.bound.context shape base s.bound.homes s.bound.facts) : Produces g q shape base s := by
  intro w slots known pol m fuel final out ran
  cases fuel with
  | zero => cases ran
  | succ k =>
    simp only [exec,advance,site,pure_bind] at ran
    cases ran
    exact proves_sound shape declared ok known.env known.context known.path

theorem refusal (site : q.code[s.pc]? = some (.ret false)) : Produces g q shape base s := by
  intro _ _ _ _ _ fuel _ _ ran
  cases fuel <;> simp [exec,advance,site,pure,Except.pure,bind,Except.bind,throw,Except.error] at ran

theorem fault (site : q.code[s.pc]? = some .fault) : Produces g q shape base s := by
  intro _ _ _ _ _ fuel _ _ ran
  cases fuel <;> simp [exec,advance,site,pure,Except.pure,bind,Except.bind,throw,Except.error] at ran

private def read (s : Site entry) (x : Arg) : Verdict {v // operand s.bound.homes x = some v} :=
  match operand s.bound.homes x with
  | some a => .ok ⟨a,rfl⟩
  | none => .error ⟨s.pc,"unknown input word"⟩

def step (q : CheckedProc) (s : Site entry) (ins : Instr) (loc : q.code[s.pc]? = some ins) :
    Verdict {next // Advances q s next} :=
  match ins with
  | .jump _ => .ok ⟨_,jump loc⟩
  | .step (.clear _) .. => .ok ⟨_,clear loc⟩
  | .step (.set _ x) .. => do
    let ⟨_,known⟩ ← read s x
    return ⟨_,assign loc known⟩
  | .step (.bin _ _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,binary loc a b⟩
  | .step (.select _ _ x y yes no) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    let ⟨_,l⟩ ← read s yes
    let ⟨_,r⟩ ← read s no
    return ⟨_,choose loc a b l r⟩
  | .step (.divmod _ _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,divmod loc a b⟩
  | .step (.cmp _ x y) .. => do
    let ⟨_,a⟩ ← read s x
    let ⟨_,b⟩ ← read s y
    return ⟨_,compare loc a b⟩
  | _ => .error ⟨s.pc,"instruction outside the word result rules"⟩

private def Route (P : Frontier.Claim) (s : Site entry) :=
  {next : List (Site entry) // (∀ t ∈ next, Frontier.At P t) → Frontier.At P s}

private def visit (g : Checked) (available : Contracts g) (q : CheckedProc) (shape : Shape) (declared : shape.valid) (base : Nat) (s : Site entry) :
    Verdict (Route (Complete g q shape base) s) :=
  match site : q.code[s.pc]? with
  | none => .error ⟨s.pc,"missing instruction"⟩
  | some (.ret true) =>
    if h : proves s.bound.context shape base s.bound.homes s.bound.facts then .ok ⟨[],fun _ => success site declared h⟩
    else .error ⟨s.pc,"cannot establish a canonical result at this return"⟩
  | some (.ret false) => .ok ⟨[],fun _ => refusal site⟩
  | some .fault => .ok ⟨[],fun _ => fault site⟩
  | some (.step (.call _ _ _ []) ..) => do
    let ⟨next,call⟩ ← invoke g available q s site
    return ⟨next,followed call⟩
  | some instr => do
    let ⟨next,moves⟩ ← step q s instr site
    return ⟨next,follows moves⟩

/-- Follow one predecessor as far as the next actual split or return.
Distinct constructors stay distinct through copies in a shared exit
block. The frontier joins them before another split can multiply paths. -/
private def straight (visit : (s : Site entry) → Verdict (Route P s)) :
    Nat → (s : Site entry) → Verdict (Route P s)
  | 0,s => .error ⟨s.pc,"the result checker requires an invariant for this loop"⟩
  | fuel+1,s => do
    match ← visit s with
    | ⟨[],done⟩ => return ⟨[],done⟩
    | ⟨[next],move⟩ =>
      let ⟨last,proof⟩ ← straight visit fuel next
      return ⟨last,fun all => move (by intro t h; cases List.mem_singleton.mp h; exact proof all)⟩
    | ⟨_::_::_,_⟩ => return ⟨[s],fun h => h s (.head _)⟩

private def extend (route : (s : Site entry) → Verdict (Route P s)) (f : Frontier entry) :
    (ss : List (Site entry)) → Verdict {g : Frontier entry //
      Frontier.Pending P g → Frontier.Pending P f ∧ ∀ s ∈ ss, Frontier.At P s}
  | [] => .ok ⟨f,fun h => ⟨h,by simp⟩⟩
  | s::ss => do
    let ⟨last,moved⟩ ← route s
    let ⟨mid,restored⟩ ← Frontier.add f last
    let ⟨next,more⟩ ← extend route mid ss
    return ⟨next,fun all =>
      let pair := more all
      let prior := restored P pair.1
      ⟨prior.1,List.forall_mem_cons.mpr ⟨moved prior.2,pair.2⟩⟩⟩

private def sweep (g : Checked) (available : Contracts g) (q : CheckedProc) (shape : Shape) (declared : shape.valid) (base : Nat) :
    List Nat → (f : Frontier entry) → Verdict (PLift (Frontier.Pending (Complete g q shape base) f))
  | [],f => Frontier.exhausted _ f
  | pc::pcs,f =>
    match current : f[pc]?.join with
    | none => sweep g available q shape declared base pcs f
    | some vars => do
      let inspect := visit (entry := entry) g available q shape declared base
      let ⟨next,advance⟩ ← inspect ⟨pc,vars⟩
      let ⟨todo,recover⟩ ← extend (straight inspect q.code.size) (f.set! pc none) next
      let ok ← sweep g available q shape declared base pcs todo
      have back := recover ok.down
      return ⟨Frontier.removed current (advance back.2) back.1⟩

/-- Process each decision point once in reverse postorder, joining
predecessors there. Unfinished backedges need a loop invariant. -/
def check (g : Checked) (q : CheckedProc) (shape : Shape) (declared : shape.valid) (base : Nat) (s : Site entry)
    (available : Contracts g := {}) :
    Verdict (PLift (Produces g q shape base s)) := do
  let some order := ControlFlow.reversePostorder? (q.code.map Instr.successors)
    | throw ⟨s.pc,"missing worker control-flow layout"⟩
  let ⟨f,first⟩ ← Frontier.push (Array.replicate q.code.size none) s
  let ok ← sweep g available q shape declared base order.order.toList f
  return ⟨(first _ ok.down).2⟩

end Vive.Compiler.ValueABI.Results
