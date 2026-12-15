-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Routing

namespace Vive.Core.Native.ObjectC.Group
open Machine (Scope)
open C.Objects.Group (Invocation)

/-- The caller checks its windows before dispatch, including at a foreign boundary. -/
structure Placement (ctx : Scope) (site : Invocation) (xs : List Nat) (ws : List CallWindow) where
  plan : List Argument
  preflight : site.tests = plan.flatMap (tests ctx)
  input : Transfers.Layout xs ws plan
  available : ∀ pair ∈ plan.zipIdx, availableWindow ctx pair.1

def Edge.placement {f g : Member p u} (e : Edge f g req site xs ws y n) : Placement (f.scope req) site xs ws :=
  ⟨e.plan,e.preflight,e.input,fun _ h => (e.kinds _ h).2.2.1⟩

section
/-- Project typed windows at the call label even when the selected
    worker is an opaque provider. -/
def typedWindow (q : CheckedProc) : Instr → Bool
  | .step (.call _ _ xs ws) .. => ws.any fun w =>
      (q.decl.slots[xs[w.position]!]?).any (·.ty.isTypedView)
  | _ => false

def typedChild : C.Views.Call.Operand → Option (Bool × C.Views.Call.Window)
  | .child _ edit w => some (edit,w)
  | _ => none

variable {p : Checked} {u : C.TranslationUnit} (f : WorkerLayout p u)

structure WindowCall (symbol : String → String) (pc : Nat) where
  name : String
  types : List Ty
  xs : List Nat
  ws : List CallWindow
  yes : Nat
  no : Nat
  instruction : f.proc.code[pc]? = some (.step (.call name types xs ws) yes no)
  site : C.Objects.Group.Invocation
  handles : Bool
  read : C.Objects.Group.lookup f.worker (C.label pc) = some (.call site handles)
  labels : f.key.2 = symbol f.key.1 ∧ site.symbol = symbol name ∧
    site.yes = C.label yes ∧ site.no = C.label no ∧ site.refusal = C.label no
  placed : Placement (Machine.scope f.proc p.records f.worker) site xs ws
  operands : site.args.map typedChild = placed.plan.map fun a =>
    (route (Machine.scope f.proc p.records f.worker) a).window.map (a.ty.isExclusiveView,·)

def readWindowCall (symbol : String → String) (pc : Nat) : Option (WindowCall f symbol pc) := do
  match ins : f.proc.code[pc]?, block : C.Objects.Group.lookup f.worker (C.label pc) with
  | some (.step (.call name types xs ws) y n), some (.call site handles) =>
    let callee ← p.findProc? name
    let ctx := Machine.scope f.proc p.records f.worker
    if arity : xs.length = callee.decl.args.length then
      match made : arguments (Transfers.sourceType f.proc) f.callViews [] callee.decl.args xs ws with
      | .error _ => none
      | .ok plan =>
        if labels : f.key.2 = symbol f.key.1 ∧ site.symbol = symbol name ∧
            site.yes = C.label y ∧ site.no = C.label n ∧ site.refusal = C.label n then
          if guards : site.tests = plan.flatMap (tests ctx) ∧
              (∀ pair ∈ plan.zipIdx, availableWindow ctx pair.1) ∧
              site.args.map typedChild = plan.map (fun a => (route ctx a).window.map (a.ty.isExclusiveView,·)) then
            let placed : Placement ctx site xs ws :=
              ⟨plan,guards.1,(Transfers.layout made arity).1,guards.2.1⟩
            return ⟨name,types,xs,ws,y,n,ins,site,handles,block,labels,placed,guards.2.2⟩
          else none
        else none
    else none
  | _,_ => none

end

open Reference
variable {f g : Member p u} {inv : C.Objects.Group.Invocation} {xs : List Nat} {ws : List CallWindow} {needed : Machine.Requirements} {y n : Nat}
variable (e : Edge f g needed inv xs ws y n) {s : Slots} {a : Argument} {j : Nat}

theorem Placement.values (e : Placement ctx inv xs ws) (pos : e.plan[j]? = some a) (win : a.window = some (w,test))
    (ready : ∀ b ∈ ws, WindowInputs s xs b) :
    ∃ v i n, readByteView s a.slot = .ok v ∧ readArg s w.start = .ok i ∧ readArg s w.count = .ok n := by
  obtain ⟨mem,rfl,_⟩ := e.input.window pos win
  have eq : xs[w.position]! = a.slot := by simp [List.getElem!_eq_getElem?_getD,(e.input.place _ _ pos).1]
  rw [←eq]
  exact (ready w mem).2

theorem Placement.accepts (e : Placement ctx inv xs ws) (pos : e.plan[j]? = some a) (win : a.window = some (w,test))
    (unique : (ws.map (·.position)).Nodup) (ready : ∀ b ∈ ws, WindowInputs s xs b)
    (valid : Transfers.Guards s e.plan) : Transfers.fits s a.slot w := by
  obtain ⟨mem,rfl,_⟩ := e.input.window pos win
  have eq : xs[w.position]! = a.slot := by simp [List.getElem!_eq_getElem?_getD,(e.input.place _ _ pos).1]
  rw [←eq]
  exact e.input.allFit valid unique ready w mem

theorem Placement.window (e : Placement ctx inv xs ws) (pos : e.plan[j]? = some a) (win : a.window = some (w,test)) :
    ctx.kind a.slot = .view w.stride ∧ ∃ t, (route ctx a).window = some t ∧
      ctx.home a.slot = some t.parent ∧ ctx.words.arg w.start = some t.start ∧ ctx.words.arg w.count = some t.count ∧ t.stride = w.stride := by
  obtain ⟨kind,has⟩ := (show ctx.kind a.slot = .view w.stride ∧ (literal ctx a.slot w).isSome by
    simpa [availableWindow,win] using e.available (a,j) (List.mem_zipIdx_iff_getElem?.mpr pos))
  obtain ⟨t,lit⟩ := Option.isSome_iff_exists.mp has
  refine ⟨kind,t,by simp [route,win,lit],?_⟩
  obtain ⟨_,home,rest⟩ := Option.bind_eq_some.mp lit
  obtain ⟨_,start,rest⟩ := Option.bind_eq_some.mp rest
  obtain ⟨_,count,v⟩ := Option.bind_eq_some.mp rest
  cases Option.some.inj v
  exact ⟨home,start,count,rfl⟩

theorem Edge.size : e.plan.length = g.worker.worker.params.length :=
  e.input.size.trans (e.arity.trans g.layout.2.1)

theorem Edge.fit (pos : e.plan[j]? = some a) : fits f g needed j a :=
  e.kinds (a,j) (List.mem_zipIdx_iff_getElem?.mpr pos)

theorem Edge.retains (hist : Reference.History p policy g.proc (entrySlots g.proc (Transfers.enter s e.plan)) pc out) :
    Transfers.Holds (Transfers.demands xs e.plan) (Transfers.enter s e.plan) out := by
  apply e.retention.returned g.found _ (Provider.History.lift hist)
  intro k hk
  have take : (g.key.1,k) ∈ e.retention.claims := e.retention.seed (List.mem_map_of_mem hk)
  obtain ⟨⟨a,j⟩,place,val⟩ := List.mem_filterMap.mp hk
  change (if Transfers.Needs xs a j then some j else none) = some k at val
  have eq : j = k := by split at val <;> first | exact Option.some.inj val | contradiction
  subst j
  have inside := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp place)).1
  exact ⟨by simpa [Transfers.enter] using inside,take⟩

end Vive.Core.Native.ObjectC.Group
