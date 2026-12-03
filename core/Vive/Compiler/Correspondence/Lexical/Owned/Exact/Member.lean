-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Running
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Headers
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Progress

/-! The checked worker has a lexical protocol. At a return,
call or release, its observation determines the next source action
from the public replies of its own invocation. -/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact
open Core Reference
variable {g : Checked} {ctx : Session g σ} {prog : Program}

def isText : Op → Bool
  | .host (.textEq ..) => true
  | _ => false

def ordinary (q : CheckedProc) (op : Op) := allowed q op && Typed.direct op && !isText op

def enabled (g : Checked) (q : CheckedProc) : Instr → Bool
  | .ret _ | .jump _ => true
  | .fault => false
  | .step (.call name _ _ []) .. => (Machine.findProc g name).isOk
  | .step (.exchange b (.lit _) e) .. => b != e
  | .step (.host (.textEq ..)) .. => true
  | .step op .. => ordinary q op

inductive Instruction (g : Checked) (q : CheckedProc) : Instr → Prop where
  | ret : Instruction g q (.ret ok)
  | jump : Instruction g q (.jump pc)
  | call (found : Machine.findProc g name = .ok target) : Instruction g q (.step (.call name ts xs []) y z)
  | item (different : x ≠ y) : Instruction g q (.step (.exchange x (.lit i) y) a b)
  | text : Instruction g q (.step (.host (.textEq a b)) y z)
  | primitive (ok : ordinary q op) : Instruction g q (.step op y z)

private theorem instruction (seen : enabled g q instr) : Instruction g q instr := by
  unfold enabled at seen
  split at seen
  · exact .ret
  · exact .jump
  · contradiction
  · rename_i name ts xs y z
    cases hit : Machine.findProc g name with
    | ok target => exact .call hit
    | error why => rw [hit] at seen; contradiction
  · exact .item (by simpa using seen)
  · exact .text
  · exact .primitive seen

structure Member (prog : Program) (g : Checked) (name : String) (q : CheckedProc) where
  lookup : g.findProc? name = some q
  internal : q.decl.nativeLeaf.isSome = false
  body : Marked.Protocol
  authored : prog.plan name = some body
  valid : Marked.Validation q (completeRoles prog.contracts (prog.contracts name) [] body) (some g)
  executable : q.code.all (enabled g q)
  terminating : ∀ pc, Settled g q pc

theorem Member.instruction (mem : Member prog g name q) {pc : Nat} (fetch : q.code[pc]? = some instr) :
    Instruction g q instr := Exact.instruction (Array.all_eq_true'.mp mem.executable _ (Array.mem_of_getElem? fetch))

structure Family (prog : Program) (g : Checked) : Prop where
  aligned : Aligned prog g
  covered : ∀ {name q}, g.findProc? name = some q → (prog.definition name).isSome → Nonempty (Member prog g name q)

private theorem Member.observed (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (now : Marked.Observes g ctx.policy ctx.oracle q pc s m h [] point m h)
    (matches_ : Acceptable prog.contracts (prog.contracts name) point) :
    prog.Next name xs (prog.history prior) (observe prog.contracts (prog.contracts name) point) := by
  refine ⟨mem.body,mem.authored,?_⟩
  apply ask_selected (past.allows mem.valid now) matches_
  rw [aligned.width mem.lookup (used.local_ mem.authored),←past.arity]
  exact entry_project q xs

theorem Member.finished (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (fetch : q.code[pc]? = some (.ret ok)) :
    prog.Next name xs (prog.history prior) (.returned ok (prog.publicSlots name s)) := by
  apply mem.observed aligned past (.ret fetch)
  exact (aligned mem.lookup (used.local_ mem.authored)).exitShape (past.reached.result fetch)

theorem Member.invoked (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (fetch : q.code[pc]? = some (.step (.call n ts args ws) y z))
    (prep : prepareCall s args ws = .ok (some (actual,parents))) (found : Machine.findProc g n = .ok target) :
    prog.Next name xs (prog.history prior) (.request (.procedure n) actual) := by
  have valid := past.reached.arguments fetch prep found
  have matches_ := aligned (q := target) (name := n) (by simpa using Provider.resolved found)
    (used.callee mem.lookup mem.authored fetch)
  have signal := mem.observed aligned past (.request fetch prep) (matches_.entryShape valid)
  simpa [observe,request,Signature.entry,matches_.1,←valid.arity] using signal

theorem Member.replaced (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (fetch : q.code[pc]? = some (.step (.exchange x (.lit i) y) a b)) :
    prog.Next name xs (prog.history prior) (.request (.item i) #[s[x]!,s[y]!]) := by
  have signal := mem.observed aligned past (.item fetch) (by simp [Acceptable,request,Shape.accepts])
  have id : (entire 2).project #[s[x]!,s[y]!] = #[s[x]!,s[y]!] := entire_project #[s[x]!,s[y]!]
  simpa [observe,request,id] using signal

theorem Member.compared (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (fetch : q.code[pc]? = some (.step (.host (.textEq x y)) a b)) :
    prog.Next name xs (prog.history prior) (.request .textEq #[s[x]!,s[y]!]) := by
  have signal := mem.observed aligned past (.text fetch) (by simp [Acceptable,request,Shape.accepts])
  have id : (entire 2).project #[s[x]!,s[y]!] = #[s[x]!,s[y]!] := entire_project #[s[x]!,s[y]!]
  simpa [observe,request,id] using signal

theorem Member.dropped (mem : Member prog g name q) (aligned : Aligned prog g)
    (past : Running ctx q xs pc s m h prior) (fetch : q.code[pc]? = some (.step op y z))
    (marked : Marked.releaseAt q op = some i) (value : liveAt s i = .ok v) :
    prog.Next name xs (prog.history prior) (.request .release #[some v]) := by
  have signal := mem.observed aligned past (.release fetch marked value) (by simp [Acceptable,request,Shape.accepts])
  have id : (entire 1).project #[s[i]!] = #[s[i]!] := entire_project #[s[i]!]
  simpa [observe,request,id,FrameOccupancy.Composition.source_slot value] using signal

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
