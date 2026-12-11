-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Dialogue.Call
import Vive.Core.Reference.Library.Dialogue.Primitive

/-! Derive a dialogue from the selected compiled procedure. The
    reader follows local instructions and inlines acyclic calls until
    a requested binding is reached. It considers both replies and
    reconnects each path to the actual saved caller. -/
namespace Vive.Core.Reference.Library.Dialogue

open Machine (findProc frame)
open Provider (Execution)

abbrev Ports := Target → Option Replies

abbrev Local (p : Checked) (q : CheckedProc) (ending : Ending) :=
  (pc : Nat) → (s : Cells) → (stack : List Saved) → Option (Plan p q pc s stack ending)

private abbrev Boundary (p : Checked) (ending : Ending) := (q : CheckedProc) → Local p q ending

def localReader (p : Checked) : Adapter.Reader world p where
  calculate := fun f a b => match f with
    | .add => some ⟨.ref (.add (.of a) (.of b)),by intro; cases a <;> cases b <;> rfl⟩
    | .sub => some ⟨.ref (.sub (.of a) (.of b)),by intro; cases a <;> cases b <;> rfl⟩
    | .shr => some ⟨.ref (.shr (.of a) (.of b)),by intro; cases a <;> cases b <;> rfl⟩
    | _ => none
  primitive := Adapter.structured? parameters

variable {ending : Ending}

private def invoke? (ports : Ports) (child : Boundary p ending) (next : Local p q ending)
    (s : Cells) (stack : List Saved) (loc : q.code[pc]? = some (.step (.call name types args []) y n)) :
    Option (Plan p q pc s stack ending) := do
  match found : findProc p name with
  | .error _ => none
  | .ok callee =>
    if let some r := ports (target name callee) then
      if arity : r.covers args.length then
        let shifted := stack.map Saved.prior
        let frame := ReplyFrame.prepare s args
        let yes ← next y (frame.receive r.yes) shifted
        let no ← next n (frame.receive r.no) shifted
        return .call loc found arity (fun | true => yes | false => no)
      none
    else
      if ordinary : callee.decl.nativeLeaf.isSome = false then
        let count := callee.decl.locals.length
        if vacant : VacantLocals callee count then
          let cells := (s.gather args).enter count
          let body ← child callee 0 cells (⟨q,pc,s,args,y,n⟩::stack)
          return .enter loc found ordinary vacant body
      none

private def advance? (ports : Ports) (next : Local p q ending) (s : Cells) (stack : List Saved)
    (loc : q.code[pc]? = some (.step op y n)) : Option (Plan p q pc s stack ending) := do
  if let some eff := (localReader p).effect? op s 0 <|> select? s op then
    return .step loc eff (← next (if eff.ok then y else n) eff.out stack)
  if let some a := action? s op then
    if (ports (.primitive a.prim)).isSome then
      let old := stack.map Saved.prior
      let yes ← next y (a.after true) old
      let no ← next n (a.after false) old
      return .action loc a (fun | true => yes | false => no)
  match op with
  | .joinStart => return .workers loc (← next y s stack) (← next n s stack)
  | .cmp _ a b =>
    let ⟨_,left⟩ ← Adapter.Reader.number s a
    let ⟨_,right⟩ ← Adapter.Reader.number s b
    return .branch loc left right (← next y s stack) (← next n s stack)
  | _ => none

private def one (ports : Ports) (p : Checked) (child resume : Boundary p ending)
    (q : CheckedProc) (finish next : Local p q ending) : Local p q ending := fun pc s stack => do
  if let some exit := finish pc s stack then return exit
  match loc : q.code[pc]? with
  | some (.ret tag) => match stack with
    | [] => none
    | k :: tail => return .resume loc (← resume k.proc (k.next tag) (k.receive s) tail)
  | some (.jump dst) => return .jump loc (← next dst s stack)
  | some (.step (.call _ _ _ []) _ _) => invoke? ports child next s stack loc
  | some (.step _ _ _) => advance? ports next s stack loc
  | _ => none

private def walk (ports : Ports) (p : Checked) (end_ : Boundary p ending)
    (child : Boundary p ending → Boundary p ending) (resume : Boundary p ending) : Nat → Boundary p ending
  | 0, _, _, _, _ => none
  | fuel+1, q, pc, s, stack =>
    let next := walk ports p end_ child resume fuel
    one ports p (child next) resume q (end_ q) (next q) pc s stack

private def follow (ports : Ports) (p : Checked) (q : CheckedProc) (finish : Local p q ending) :
    Nat → Local p q ending
  | 0, _, _, _ => none
  | fuel+1, pc, s, stack =>
    let skip : Boundary p ending := fun _ _ _ _ => none
    one ports p skip skip q finish (follow ports p q finish fuel) pc s stack

private def read (ports : Ports) (p : Checked) (end_ : Boundary p ending) : Nat → Boundary p ending → Boundary p ending
  | 0, _, _, _, _, _ => none
  | depth+1, resume, q, pc, s, stack =>
    walk ports p end_ (read ports p end_ depth) resume q.code.size q pc s stack

structure Summary (p : Checked) (q : CheckedProc) (s : Cells) (ending : Ending := returned) where
  script : Script
  follows : ∀ {σ : Type} {oracle : Provider.Oracle σ} {e : Env} {host stop mem final},
    Supplied p oracle script e host →
    (Execution p e.policy oracle (frame q (e.slots s)) [] e.mem host stop mem final ↔
      Then ending p oracle script e host stop mem final)

theorem Summary.sound (summary : Summary p q s) (supplied : Supplied p oracle summary.script e host) :
    Execution p e.policy oracle (frame q (e.slots s)) [] e.mem host stop mem final ↔
      Runs p oracle summary.script e host stop mem final :=
  (summary.follows supplied).trans Then.direct

private def start? (p : Checked) (q : CheckedProc) (s : Cells) (run : Local p q ending) :
    Option (Summary p q s ending) := do
  guard (q.decl.args.length == s.size)
  let n := q.decl.locals.length
  if vacant : VacantLocals q n then
    let plan ← run 0 (s.enter n) []
    return ⟨plan.script,fun {σ} {oracle} {e} {host} {stop} {mem} {final} supplied => by
      have covers := plan.follows (stop := stop) (mem := mem) (final := final) supplied
      simpa [site,Adapter.site,Env.stack,frame,(world e).enter s vacant] using covers⟩
  none

private def terminal (p : Checked) : Boundary p returned := fun q pc _ stack =>
  match stack, loc : q.code[pc]? with
  | [], some (.ret _) => some (.done loc)
  | _, _ => none

def summarize? (ports : Ports) (p : Checked) (q : CheckedProc) (s : Cells) : Option (Summary p q s) :=
  start? p q s (read ports p (terminal p) p.procs.length (fun _ _ _ _ => none) q)

/-- Follow local instructions and declared calls up to the selected boundary. -/
def summarizeTo? (ports : Ports) (p : Checked) (q : CheckedProc) (end_ : Local p q ending) (s : Cells) :
    Option (Summary p q s ending) :=
  start? p q s (follow ports p q end_ q.code.size)

end Vive.Core.Reference.Library.Dialogue
