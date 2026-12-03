-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Queries
import Vive.Compiler.Correspondence.Lexical.Measured
import Vive.Compiler.Correspondence.Lexical.Dispatch

/-! Calls and primitive accesses both consume one source request and
    continue with the appropriate returned words and world. The
    primitive correspondence fixes the post-store memory exactly. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
open Region.Reference (World Local activation)

def State.received (s : State) (dst : Option Nat) (r : Option Row) :=
  let t := s.reply [] [] r
  match dst,r with
  | some i,some (_::_) => t.put i (.input 0)
  | _,_ => t

theorem State.Valid.received (h : State.Valid s v slots width) (room : ∀ i ∈ dst, i < width)
    (mode : fitsReply r value) :
    (s.received dst r).Valid (v.next value) (Access.save dst value slots) width := by
  have t := h.receive mode
  cases dst with
  | none => exact t
  | some i =>
    rcases r with _|(_|⟨a,as⟩) <;> rcases value with _|(_|⟨x,xs⟩) <;> try exact t
    all_goals try cases mode
    simpa [State.received,Access.save,Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend] using t.put (room i rfl) (.input 0)

private def mark (s : State) (kind : Access) (name : String) (mode : Option Row) :=
  if kind = .length ∧ mode.isSome then s.measure name (.input 0) else s

private theorem marked {v : Valuation} {kind : Access} (h : State.Valid s (v.next value) slots width)
    (root : v.roots name = some d) (same : (kind.apply d m args).1 = value) (ok : fitsReply r value) :
    (mark s kind name r).Valid (v.next value) slots width := by
  unfold mark
  split
  · rename_i yes
    obtain ⟨rfl,flag⟩ := yes
    have val : value = some [d.size.toUInt64] := by
      have ok_ := ok.flag.symm.trans flag
      cases args with
      | nil => exact same.symm
      | cons _ _ => rw [←same] at ok_; cases ok_
    refine h.measure root ?_
    simp [val,Term.eval,Valuation.next,Valuation.prepend,Inputs.prepend]
  · exact h

def Query.next (q : Query proc pc s root kind ts) (mode : Option Row) :=
  Node.here (if mode.isSome then q.yes else q.no) (mark (s.received q.dst mode) kind root mode)

def receipt (q : CheckedProc) (modes : List (Option Row)) (next : Option Row → Node)
    (v : Valuation) (value : Option Packet) (x : World σ) (y : Region.Reference.State σ) :=
  ∃ r ∈ modes, fitsReply r value ∧ ∃ slots,
    (next r).state.Valid (v.next value) slots q.decl.slots.length ∧ y = (next r).site.pack q slots x

private theorem ordinary {q : CheckedProc} (loc : q.code[pc]? = some (.step op y n))
    (run : runOp policy slots m op = .ok out) :
    Machine.advance p policy ⟨q,pc,slots⟩ [] m =
      .ok (.next ⟨q,if out.ok then y else n,out.slots⟩ [] out.mem) := by
  simp only [Machine.advance,loc]
  split <;> first | contradiction | skip
  all_goals rename_i eq; cases eq
  · cases run
  · simp [run,bind,Except.bind,pure,Except.pure]

theorem Query.issue (q : Query proc pc s root kind ts) (allow : Imports.access imp root kind) (a : Agreement imp p policy oracle calls meaning (Valuation.roots v))
    (seen : s.Valid v slots proc.decl.slots.length)
    (rest : ∀ {out x y}, receipt proc q.modes q.next v out x y →
      Follows (activation p policy oracle calls) meaning (k out) x y post (cost-1)) :
    Follows (activation p policy oracle calls) meaning (.ask (.access root kind) (ts.eval v) k)
      world ((Site.here pc).pack proc slots world) post cost := by
  obtain ⟨d,known,step⟩ := q.step seen
  obtain ⟨run,r,match_,works⟩ := step policy world.1
  let out := kind.apply d world.1 (ts.eval v)
  let state := (out.2,world.2)
  let frame := Access.save q.dst out.1 slots
  let loc := (q.next r).site
  have actual : Machine.advance p policy ⟨proc,pc,slots⟩ [] world.1 = .ok (loc.target proc frame out.2) := by
    simpa only [loc,next,Node.here,Site.target,frame,Access.effect,works.flag] using ordinary (p := p) q.location run
  have receive : receipt proc q.modes q.next v out.1 state (loc.pack proc frame state) :=
    ⟨r,match_,works,frame,marked (seen.received q.room works) known rfl works,rfl⟩
  refine Follows.ask (P := receipt proc q.modes q.next v) (k := k) (fun h => h) ?_ ?_ rest
  · intro result x h
    obtain ⟨eq,same⟩ := (a.access allow known).mp h
    change out = (result,x.1) at eq
    have val : out.1 = result := congrArg Prod.fst eq
    have final : state = x := Prod.ext (congrArg Prod.snd eq) same.symm
    rw [←val,←final]
    exact ⟨_,Local.direct (.ordinary actual) loc.zero,receive⟩
  · intro tr y h
    obtain ⟨rfl,rfl⟩ := Local.unique actual loc.zero h
    exact ⟨rfl,out.1,state,(a.access allow known).mpr ⟨rfl,rfl⟩,receive⟩

structure Interaction (w : Worker) (pc : Nat) (s : State) (key : Request) (ts : Terms) where
  modes : List (Option Row)
  next : Option Row → Node
  issue : ∀ {σ α : Type} {oracle : Provider.Oracle σ} {k : Option Packet → Computation α}
    {meaning p policy calls v slots world post cost},
    Agreement w.imports p policy oracle calls meaning (Valuation.roots v) → s.Valid v slots w.proc.decl.slots.length →
    (∀ {out x y}, receipt w.proc modes next v out x y → Follows (activation p policy oracle calls) meaning (k out) x y post (cost-1)) →
    Follows (activation p policy oracle calls) meaning (.ask key (ts.eval v) k)
      world ((Site.here pc).pack w.proc slots world) post cost

private def launchMode (allowed : Bool) : Option Row := if allowed then some [] else none

private def launch (g n : String) (w : Worker) (pc : Nat) (s : State) (tasks : w.imports.tasks)
    (site : w.proc.code[pc]? = some (.step (w.imports.denials.gate g n) yes no)) : Interaction w pc s (.launch g n) [] := by
  let choices := [none,some ([] : Row)]
  let next := fun mode : Option Row => Node.here (if mode.isSome then yes else no) (s.reply [] [] mode)
  refine ⟨choices,next,?_⟩
  intro σ α oracle k meaning p policy calls v slots world post cost a valid cont
  let grant := w.imports.denials.allow policy g n
  let mode := launchMode grant
  let answer := Task.answer grant
  let dest := (next mode).site
  have fit : fitsReply mode answer := by cases h : grant <;> simp [mode,launchMode,answer,Task.answer,h,fitsReply,Row.holds]
  have mem : mode ∈ choices := by cases h : grant <;> simp [choices,mode,launchMode,h]
  have h : Machine.advance p policy ⟨w.proc,pc,slots⟩ [] world.1 = .ok (dest.target w.proc slots world.1) := by
    unfold Denials.gate at site
    split at site <;> rename_i mask <;> cases h : policy.admitParallel <;>
      simp [Machine.advance,site,runOp,dest,next,mode,grant,Denials.allow,mask,denyOp,readArg,IR.Cmp.eval,
        launchMode,h,Node.here,Site.target,bind,Except.bind,pure,Except.pure]
  have seen : receipt w.proc choices next v answer world (dest.pack w.proc slots world) :=
    ⟨mode,mem,fit,_,valid.receive fit,rfl⟩
  refine Follows.ask (P := receipt w.proc choices next v) (k := k) (fun e => e) ?_ ?_ cont
  · rintro result t reply
    obtain ⟨rfl,eq⟩ := (a.launch tasks).mp reply
    subst t
    exact ⟨_,Local.direct (.ordinary h) dest.zero,seen⟩
  · rintro tr out step
    obtain ⟨rfl,rfl⟩ := Local.unique h dest.zero step
    exact ⟨rfl,answer,world,(a.launch tasks).mpr ⟨rfl,rfl⟩,seen⟩

def Interaction.read (w : Worker) (pc : Nat) (s : State) (key : Request) (ts : Terms) :
    Result (Interaction w pc s key ts) :=
  match key with
  | .launch g n =>
    match site : w.proc.code[pc]?,ts with
    | some (.step .joinStart ..),[] =>
      if h : w.imports.tasks ∧ (g,n) ∉ w.imports.denials then
        .ok (launch g n w pc s h.1 (by simpa [Denials.gate,h.2] using site))
      else .error "unexpected launch decision"
    | some (.step (.cmp .eq (.lit 0) (.lit 1)) ..),[] =>
      if h : w.imports.tasks ∧ (g,n) ∈ w.imports.denials then
        .ok (launch g n w pc s h.1 (by simpa [Denials.gate,h.2,denyOp] using site))
      else .error "unexpected launch denial"
    | _,_ => .error "expected a task admission"
  | .procedure name ports => do
    let d ← Dispatch.read w pc s (.procedure name ports) ts
    return ⟨d.modes,d.next,d.issue⟩
  | .access root kind => do
    if auth : w.imports.access root kind then
      let q ← Query.read w.proc pc s root kind ts
      return ⟨q.modes,q.next,q.issue auth⟩
    throw s!"missing view capability '{root}'"

def Interaction.atPC (q : CheckedProc) (pc : Nat) (denials : Denials := []) :=
  match (q.code[pc]? : Option Instr) with
  | some (.step op ..) => (op matches .joinStart | .call .. | .len .. | .load .. | .byteLoad .. | .byteStore ..) ||
      (!denials.isEmpty && (op matches .cmp .eq (.lit 0) (.lit 1)))
  | _ => false

end Vive.Compiler.Correspondence.Lexical
