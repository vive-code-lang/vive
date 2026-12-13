-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Observations
import Vive.Core.Reference.WindowCall

namespace Vive.Compiler.Correspondence.Frame.Order
open Core Reference
variable {worker : CheckedProc}

/-- The ordered reply delivered to a projected argument contains the
    descriptor from the suspended caller on both worker exits. -/
theorem Reply.parent (reply : Reply g policy (invocation s name ts args ws) ok out)
    (target : g.findProc? name = some worker) (ordinary : worker.decl.nativeLeaf = none)
    (hit : w ∈ ws) (arg : args[w.position]? = some i) : out[w.position]! = s[i]! := by
  obtain ⟨values,parents,_,_,returned,prep,path,_,rfl⟩ := reply.worker target ordinary
  change prepareCall s args ws = .ok (some (values,parents)) at prep
  have bound : w.position < returned.size := by
    have pos := (List.getElem?_eq_some_iff.mp arg).1
    rw [path.frame_size,entrySlots,Array.size_append,prepare_size prep]
    omega
  exact restore_window prep hit arg bound

/-- A projected argument restored last retains its parent in the resumed
    caller. The caller also keeps the descriptor on preflight refusal. -/
theorem Performs.parent (step : Performs g dec policy s (.call name ts args ws) sample ok t)
    (target : g.findProc? name = some worker) (ordinary : worker.decl.nativeLeaf = none)
    (hit : w ∈ ws) (arg : args[w.position]? = some i)
    (last : i ∉ args.drop (w.position+1)) (inside : i < s.size) : t[i]? = s[i]? := by
  cases step with
  | scheduled raw => cases raw
  | primitive raw | denied raw => contradiction
  | declined _ => rfl
  | returned reply =>
    exact restored_slot arg last inside (reply.parent target ordinary hit arg)

variable {parent : ByteView}

theorem Reply.window (reply : Reply g policy (invocation s name ts args [w]) ok out)
    (target : g.findProc? name = some worker) (ordinary : worker.decl.nativeLeaf = none)
    (view : readByteView s args[w.position]! = .ok parent)
    (start : readArg s w.start = .ok first) (count : readArg s w.count = .ok width) :
    ∃ child supply pc slots, parent.window first.toNat width.toNat w.stride = some child ∧
      Provider.History g policy supply worker (entrySlots worker (windowArgs s args w.position child)) pc slots ∧
      worker.code[pc]? = some (.ret ok) ∧ out = slots.set! w.position (some (.byteView parent)) := by
  obtain ⟨values,parents,_,_,_,prep,path,ret,rfl⟩ := reply.worker target ordinary
  change prepareCall s args [w] = .ok (some (values,parents)) at prep
  rw [prepare_single view start count] at prep
  cases chosen : parent.window first.toNat width.toNat w.stride with
  | none => simp [chosen] at prep
  | some child =>
    simp only [chosen,Option.map_some,Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at prep
    obtain ⟨rfl,rfl⟩ := prep
    exact ⟨child,_,_,_,rfl,path,ret,rfl⟩

/-- After reading the parent and coordinates, the logical index decides
    whether the call proceeds. The child occupies one byte exactly at the
    requested offset. The worker history yields its terminal frame and status. -/
theorem Performs.cell (step : Performs g dec policy s (.call name ts args [w]) sample ok t)
    (target : g.findProc? name = some worker) (ordinary : worker.decl.nativeLeaf = none)
    (view : readByteView s args[w.position]! = .ok parent)
    (start : readArg s w.start = .ok logical) (count : readArg s w.count = .ok 1) (byte : w.stride = 1) :
    let request := invocation s name ts args [w]
    if logical.toNat < parent.length then
      let values := windowArgs s args w.position (parent.cell logical.toNat)
      ∃ supply pc slots, Provider.History g policy supply worker (entrySlots worker values) pc slots ∧
        worker.code[pc]? = some (.ret ok) ∧
        let out := slots.set! w.position (some (.byteView parent))
        sample = .returned request ok out ∧ t = restoreArgs (moveArgs s args) args out
    else sample = .declined request ∧ ok = false ∧ t = s := by
  cases step with
  | primitive run | denied run => contradiction
  | scheduled op => cases op
  | declined prep =>
    rw [prepare_single view start count] at prep
    by_cases inside : logical.toNat < parent.length
    · simp [byte,ByteView.window_one,inside] at prep
    · simp [inside]
  | returned reply =>
    obtain ⟨child,_,_,_,read,history,ret,rfl⟩ := reply.window target ordinary view start count
    by_cases inside : logical.toNat < parent.length
    · simp [byte,ByteView.window_one,inside] at read
      cases read
      simp only [inside,↓reduceIte]
      exact ⟨_,_,_,history,ret,rfl,rfl⟩
    · simp [byte,ByteView.window_one,inside] at read

end Vive.Compiler.Correspondence.Frame.Order
