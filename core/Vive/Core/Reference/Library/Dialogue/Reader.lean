-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Call

/-! Derive a dialogue from the selected compiled procedure. The
    reader follows local instructions and inlines acyclic calls until
    a requested binding is reached. It considers both replies and
    reconnects each path to the actual saved caller. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (findProc frame)
open Provider (Execution)

abbrev Ports := Target → Option Replies

private abbrev Continue (p : Checked) :=
  (q : CheckedProc) → (pc : Nat) → (s : Cells) → (stack : List Saved) → Option (Plan p q pc s stack)

private def localReader (p : Checked) : Adapter.Reader world p where
  primitive := Adapter.structured? parameters

private def walk (ports : Ports) (p : Checked) (child : Continue p → Continue p) (resume : Continue p) :
    Nat → Continue p
  | 0, _, _, _, _ => none
  | fuel+1, q, pc, s, stack => do
    let next := walk ports p child resume fuel
    match loc : q.code[pc]? with
    | some (.ret tag) => match stack with
      | [] => return .done loc
      | k :: tail => return .resume loc (← resume k.proc (k.next tag) (k.receive s) tail)
    | some (.jump dst) => return .jump loc (← next q dst s stack)
    | some (.step (.call name _ args []) y n) =>
      match found : findProc p name with
      | .error _ => none
      | .ok callee =>
        if let some r := ports (target name callee) then
          if arity : r.covers args.length then
            let shifted := stack.map Saved.prior
            let yes ← next q y (r.yes.restore s args) shifted
            let no ← next q n (r.no.restore s args) shifted
            return .call loc found arity (fun | true => yes | false => no)
          none
        else
          if ordinary : callee.decl.nativeLeaf.isSome = false then
            let count := callee.decl.locals.length
            if vacant : VacantLocals callee count then
              let cells := (s.gather args).enter count
              let body ← child next callee 0 cells (⟨q,pc,s,args,y,n⟩::stack)
              return .enter loc found ordinary vacant body
          none
    | some (.step op y n) =>
      if let some eff := (localReader p).effect? op s 0 then
        return .step loc eff (← next q (if eff.ok then y else n) eff.out stack)
      match op with
      | .cmp _ a b =>
        let ⟨_,left⟩ ← Adapter.Reader.number s a
        let ⟨_,right⟩ ← Adapter.Reader.number s b
        return .branch loc left right (← next q y s stack) (← next q n s stack)
      | _ => none
    | _ => none

private def read (ports : Ports) (p : Checked) : Nat → Continue p → Continue p
  | 0, _, _, _, _, _ => none
  | depth+1, resume, q, pc, s, stack =>
    walk ports p (read ports p depth) resume q.code.size q pc s stack

structure Summary (p : Checked) (q : CheckedProc) (s : Cells) where
  script : Script
  sound : ∀ {σ : Type} {oracle : Provider.Oracle σ} {e : Env} {host stop mem final},
    Supplied p oracle script e host →
    (Execution p e.policy oracle (frame q (e.slots s)) [] e.mem host stop mem final ↔
      Runs p oracle script e host stop mem final)

def summarize? (ports : Ports) (p : Checked) (q : CheckedProc) (s : Cells) : Option (Summary p q s) := do
  let n := q.decl.locals.length
  if vacant : VacantLocals q n then
    let plan ← read ports p p.procs.length (fun _ _ _ _ => none) q 0 (s.enter n) []
    return ⟨plan.script,fun {σ} {oracle} {e} {host} {stop} {mem} {final} supplied => by
      have covers := plan.sound (stop := stop) (mem := mem) (final := final) supplied
      simpa [site,Adapter.site,Env.stack,frame,(world e).enter s vacant] using covers⟩
  none

end Vive.Core.Reference.Library.Dialogue
