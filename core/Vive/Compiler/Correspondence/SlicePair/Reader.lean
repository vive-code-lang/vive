-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.SlicePair.Guard
import Vive.Compiler.Correspondence.SlicePair.Disposal
import Vive.Compiler.Correspondence.Equality

/-! Check every path of a selected split or range wrapper against
    its ordered guard tree. At dispatch the full vector and both
    returning continuations must implement the declared grant. -/
namespace Vive.Compiler.Correspondence.SlicePair
open Core Reference Library

def harmless : Cell → Bool | .word _ | .vacant => true | _ => false

structure Site (k : Kind) (n : Nat) (target : String) (q : CheckedProc) (pc : Nat) (s : Template) where
  args : List Nat
  yes : Nat
  no : Nat
  call : q.code[pc]? = some (.step (.call target [] args []) yes no)
  supply : s.gather args = k.call n false
  width : args.length ≤ (k.call n true).size
  reply : Prefix (k.row n true) (s.restore args (k.call n true))
  saved : (s.clear args).toList.all harmless
  accepted : q.code[yes]? = some (.ret true)
  refused : q.code[no]? = some (.ret false)

def site? (k : Kind) (n : Nat) (target : String) (q : CheckedProc) (pc : Nat) (s : Template) :
    Option (Site k n target q pc s) :=
  match h : q.code[pc]? with
  | some (.step (.call name [] args []) y no) =>
    if ok : name = target ∧ s.gather args = k.call n false ∧ args.length ≤ (k.call n true).size ∧
        Prefix (k.row n true) (s.restore args (k.call n true)) ∧ (s.clear args).toList.all harmless ∧ q.code[y]? = some (.ret true) ∧ q.code[no]? = some (.ret false) then
      some ⟨args,y,no,by rw [h,ok.1],ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,ok.2.2.2.2.2.2⟩
    else none
  | _ => none

inductive Code (drops : List Nat) (k : Kind) (n : Nat) (target : String) (q : CheckedProc) : Guard → Nat → Template → Prop where
  | passed (call : Site k n target q pc s) : Code drops k n target q .pass pc s
  | refused (ret : ResidentEdit.Refuse q pc drops) (same : Prefix (k.row n false) s) : Code drops k n target q .refuse pc s
  | test (op : q.code[pc]? = some (.step (.cmp .le x y) l r)) (a : s.number? x = some (.ref lhs)) (b : s.number? y = some (.ref rhs))
      (yes : Code drops k n target q ok l s) (no : Code drops k n target q fail r s) : Code drops k n target q (.le lhs rhs ok fail) pc s
  | jump (op : q.code[pc]? = some (.jump dst)) (more : Code drops k n target q guards dst s) : Code drops k n target q guards pc s
  | step (hit : q.code[pc]? = some (.step op y z)) (step : Adapter.Effect (world n) op s 0)
      (next : Code drops k n target q guards (if step.ok then y else z) step.out) : Code drops k n target q guards pc s

def check (drops : List Nat) (p : Checked) (k : Kind) (n : Nat) (target : String) (q : CheckedProc) :
    Nat → (guards : Guard) → (pc : Nat) → (s : Template) → Option (PLift (Code drops k n target q guards pc s))
  | 0,_,_,_ => none
  | fuel+1,guards,pc,s =>
    match h : q.code[pc]?,guards with
    | some (.ret false),.refuse | some (.step (.drop _) ..),.refuse =>
      if same : Prefix (k.row n false) s then
        (ResidentEdit.refuse? q (fuel+1) pc drops).map fun exit_ => ⟨.refused exit_.down same⟩
      else none
    | some (.step (.call ..) ..),.pass => (site? k n target q pc s).map fun c => ⟨.passed c⟩
    | some (.step (.cmp .le x y) l r),.le lhs rhs a b => do
      if names : s.number? x = some (.ref lhs) ∧ s.number? y = some (.ref rhs) then
        let yes ← check drops p k n target q fuel a l s
        let no ← check drops p k n target q fuel b r s
        return ⟨.test h names.1 names.2 yes.down no.down⟩
      none
    | some (.jump dst),g => do
      let next ← check drops p k n target q fuel g dst s
      return ⟨.jump h next.down⟩
    | some (.step op y no),g => do
      let eff ← (reader p n).effect? op s 0
      let next ← check drops p k n target q fuel g (if eff.ok then y else no) eff.out
      return ⟨.step h eff next.down⟩
    | _,_ => none

def start (k : Kind) (n : Nat) (q : CheckedProc) := (k.row n false).enter q.decl.locals.length

def releases (handler : CheckedProc) (k : Kind) (n : Nat) := (discarded handler n).map (k.width + ·)

structure Worker (k : Kind) (n : Nat) (p : Checked) (q : CheckedProc) where
  name : String
  handler : CheckedProc
  found : p.findProc? name = some handler
  ordinary : handler.decl.nativeLeaf = none
  locals : VacantLocals q q.decl.locals.length
  tree : Code (releases handler k n) k n name q k.guards 0 (start k n q)

def worker? (p : Checked) (q : CheckedProc) (k : Kind) (n : Nat) : Option (Worker k n p q) := do
  let name ← q.code.toList.findSome? (fun | .step (.call target ..) .. => some target | _ => none)
  match found : p.findProc? name with
  | some handler =>
    if h : handler.decl.nativeLeaf.isNone ∧ VacantLocals q q.decl.locals.length then
      let ok ← check (releases handler k n) p k n name q q.code.size k.guards 0 (start k n q)
      return ⟨name,handler,found,Option.isNone_iff_eq_none.mp h.1,h.2,ok.down⟩
    none
  | none => none

end Vive.Compiler.Correspondence.SlicePair
