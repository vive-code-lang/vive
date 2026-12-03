-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Ordered.Checker
import ViveProofs.ABI.Mapped.Bodies.Ordered.Pretest

/-! Each ordinary or affine C transition realizes its original
labeled block. The scope invariant supplies the exact omitted
bounds test and the value of a replacement cache operand. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

open Body (Point)
variable {ctx : Cursor} {s : Cells} {vs : Vars} {forms : Forms} {r : Region} {m : Mode} {row : Row}
variable {space : Space} {b base : Block} {pt : Point}

def project (pt : Point) : Point := ⟨canonical pt.label,pt.cells⟩
def Follows (out : Table) (pt : Point) := ∃ mode, (pt.label,mode) ∈ out ∧ Sound mode pt.cells

def Realizes (space : Space) (vs : Vars) (m : Mode) (s : Cells) (b base : Block) (pre : Cells) :=
  ∀ point, base.execute space pre vs = some point →
    ∃ hot, b.execute space s vs = some hot ∧ project hot = point ∧ Follows (edges vs m b) hot

private theorem ordinary (ok : rename b = some base) :
    (b.execute space s vs).map project = base.execute space s vs := by
  cases b <;> try contradiction
  all_goals cases Option.some.inj ok
  case jump => rfl
  case assign d e dst => cases val : e.eval space s vs <;> simp [Block.execute,project,val]
  case branch t y n =>
    cases val : t.eval space s with
    | none => simp [Block.execute,val]
    | some v => cases v <;> simp [project,Block.execute,val]
  case get d src e idx y n =>
    cases found : s src with
    | none => simp [Block.execute,found]
    | some v =>
      cases v <;> simp [Block.execute,found]
      case sequence v =>
        cases hit : Body.word s idx with
        | none => simp
        | some i =>
          by_cases bound : v.count ≤ i <;> cases load : e.load space v i <;> simp [bound,load,project]

private theorem tracking (sound : Sound m s) (ok : (rename b).isSome) (ran : b.execute space s vs = some pt) :
    Follows (edges vs m b) pt := by
  cases b <;> try contradiction
  case jump => cases ran; exact ⟨_,.head _,sound⟩
  case assign d e next =>
    obtain ⟨v,hit,done⟩ := Option.bind_eq_some.mp ran
    cases Option.some.inj done
    exact ⟨_,.head _,sound.store hit⟩
  case branch test y n =>
    obtain ⟨v,_,done⟩ := Option.bind_eq_some.mp ran
    cases Option.some.inj done
    cases v <;> exact ⟨m,by simp [edges],sound⟩
  case get d src e idx y n =>
    obtain ⟨ptr,read,more⟩ := Option.bind_eq_some.mp ran
    cases ptr <;> try contradiction
    case sequence v =>
      obtain ⟨i,num,more⟩ := Option.bind_eq_some.mp more
      change (if !(i < v.count) then some (Point.mk n s) else (e.load space v i).bind (fun x => some ⟨y,Body.put s d x⟩)) = some pt at more
      split at more
      · cases Option.some.inj more
        exact ⟨m,by simp [edges],sound⟩
      · obtain ⟨x,hit,done⟩ := Option.bind_eq_some.mp more
        have got : (Body.Expr.item src e idx).eval space s vs = some x := by simp [Body.Expr.eval,read,num,hit]
        cases Option.some.inj done
        exact ⟨_,.head _,sound.store got⟩

private theorem aligned (sound : Sound m s) (ok : (rename b).isSome)
    (eq : (b.execute space s vs).map project = base.execute space s vs) :
    Realizes space vs m s b base s := by
  intro p run_
  obtain ⟨v,hit,same⟩ := Option.map_eq_some'.mp (eq.trans run_)
  exact ⟨v,hit,same,tracking sound ok hit⟩

theorem plain (sound : Sound m s) (ok : rename b = some base) : Realizes space vs m s b base s :=
  aligned sound (by rw [ok]; rfl) (ordinary ok)

theorem cached {scope : Scope} (sound : Sound (some scope) s)
    (h : term vs scope.forms x = some f) (g : term vs scope.forms y = some f) :
    Realizes space vs (some scope) s (.assign d x dst) (.assign d y (canonical dst)) s := by
  apply aligned sound rfl
  cases sound with
  | active ready _ =>
    simp [Block.execute, Known.term ready.known h space, Known.term ready.known g space,project]

theorem elided {scope : Scope} (sound : Sound (some scope) s) (fits : bounded scope src f)
    (h : scope.forms.arg x = some f) (g : scope.forms.arg y = some f) :
    Realizes space vs (some scope) s (.assign d (.item src e x) dst)
      (.get d src e y (canonical dst) miss) s := by
  apply aligned sound rfl
  cases sound with
  | @active _ c _ ready lt =>
    obtain ⟨eq,slope,offset⟩ := fits
    have range := ready.base.inside lt f slope offset
    have view : s src = some (.sequence c.view) := eq ▸ ready.base.2.1
    simp only [Block.execute,Body.Expr.eval,view,Known.word ready.known h,Known.word ready.known g]
    have no : ¬c.view.count ≤ eval c.i f := Nat.not_le.mpr range
    cases access : e.load space c.view (eval c.i f) <;> simp [no,access,project]

end ViveProofs.ABI.Mapped.Bodies.Ordered
