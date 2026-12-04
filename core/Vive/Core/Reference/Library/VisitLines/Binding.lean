-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.VisitLines.Walk
import Vive.Core.Reference.Provider.Boundary
import Vive.Core.Reference.Provider.ReplayComplete

/-! Check the concrete provider ABI and its instantiated
    callback target. Publishing a completed walk retains
    the edited receiver and original view. Only success
    publishes the staged word. -/
namespace Vive.Core.Reference.Library.VisitLines

abbrev symbol := "visit_lines"

def calls (p : Checked) (q : CheckedProc) :=
  q.code.any (fun ins => match ins with
    | .step (.call name ..) .. => (p.findProc? name).any (·.decl.foreignSymbol == some symbol)
    | _ => false)

def Route (d : Proc) := d.args.length = 3 ∧ ∀ i : Fin 3, ∀ b : Bool, let arg := d.args[i.val]!
  arg.live = decide (i.val < 2) ∧ d.liveOnExit b arg = (i.val < 2 || b)

instance : Decidable (Route d) := by unfold Route; infer_instance

def staged (weight : Option UInt64) : Slots := #[none,none,weight.map Value.word]

theorem Route.commit (route : Route d) :
    Provider.commit d (args receiver part) (staged val) val.isSome = published receiver part val := by
  apply Array.ext
  · simpa [Provider.commit,published] using route.1
  intro i hi hj
  have bound : i < 3 := hj
  have infos := route.2 ⟨i,bound⟩ val.isSome
  have valid : i < d.args.length := by rw [route.1]; exact bound
  simp only [getElem!_pos d.args i valid] at infos
  rw [←getElem!_pos _ i hi,Provider.commit_at (getElem?_pos d.args i valid),infos.1,infos.2]
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · rfl
  · rfl
  · cases val <;> rfl

def stage (d : Proc) (data : ByteView) : Reply → Machine.Stop
  | .returned ctx v => .returned v.isSome (Provider.commit d (args ctx data) (staged v) v.isSome)
  | .fault why => .fault why

theorem Route.post (s : Route d) : stage d data (.returned receiver w) = .returned w.isSome (published receiver data w) := by
  rw [stage,s.commit]

structure Binding (src : Program) (p : Checked) (d : Proc) where
  proc : CheckedProc
  boundary : Provider.Boundary src p d
  called : Provider.Callback p d proc
  role : d.nativeLeaf = some (.external symbol)
  route : Route d

def bind? (src : Program) (p : Checked) (host : CheckedProc) : Option (Binding src p host.decl) := do
  match role : host.decl.nativeLeaf with
  | some (.external name) =>
    if h : name = symbol ∧ Route host.decl then
      let b ← (Provider.certify src p host).toOption
      if let .callback q called _ := b.handler then return ⟨q,b,called,by rw [role,h.1],h.2⟩
    none
  | _ => none

end Vive.Core.Reference.Library.VisitLines
