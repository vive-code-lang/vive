-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Mapped.Bodies.Ordered.Route

/-! Combine the preheader and latch with the source comparison.
Each comparison is a single paired step, including a cold fallback
or the private updates followed by the actual for condition. -/
namespace ViveProofs.ABI.Mapped.Bodies.Ordered
open Vive.Core Native.MappedC.Bodies Native.MappedC.Bodies.Ordered
open Vive.C.Mapped
open Body (Cells Vars Space Span Gate Region Iteration Updates Branch Block)

open Body (Point)
variable {ctx : Cursor} {s pre : Cells} {vs : Vars} {forms : Forms} {r : Region} {m : Mode} {row : Row}
variable {space : Space} {b base : Block} {entry : Bool} {pt : Point}
variable {schema : Native.MappedC.Schema} {mem : Reference.Memory} {slots : Reference.Slots}

private theorem fallback (eq : r.execute entry space s vs .specified = r.slow.run space s) :
    Realizes space vs m s (.ordered r entry) (head r.slow) s := by
  intro pt done
  obtain ⟨yes,test,returned⟩ := Option.bind_eq_some.mp done
  cases Option.some.inj returned
  refine ⟨⟨if yes then r.slow.yes else r.slow.no,s⟩,?_,?_,?_⟩
  · simp [Block.execute,eq,Branch.run,test]
  · cases yes <;> rfl
  · cases yes <;> exact ⟨none,by simp [edges],.outside⟩

private theorem hot (eq : r.execute entry space s vs .specified = r.fast.run space pre)
    (legal : Legal vs row r forms) (targets : routes r.slow r.fast)
    (tested : Tested r.gate ctx.lap.toNat) (ready : Ready r forms ctx pre) :
    Realizes space vs m s (.ordered r entry) (head r.slow) pre := by
  intro pt done
  obtain ⟨lhs,rhs⟩ := tests (space := space) legal ready tested
  obtain ⟨_,_,_,_,_,start,_,_⟩ := legal
  let yes := decide (ctx.lap < ctx.laps) == r.continuesOnTrue
  refine ⟨⟨if yes then r.fast.yes else r.fast.no,pre⟩,?_,?_,?_⟩
  · simp [Block.execute,eq,Branch.run,rhs,yes]
  · simp only [head,Block.execute,lhs,Option.bind_some,Option.some.injEq] at done
    cases go : yes <;> simpa [project,yes,go,←targets.1,←targets.2] using done
  · by_cases live : ctx.lap < ctx.laps
    · exact ⟨some ⟨r,forms⟩,by cases go : r.continuesOnTrue <;> simp [edges,start,yes,live,go],.active ready live⟩
    · exact ⟨none,by cases go : r.continuesOnTrue <;> simp [edges,yes,live,go],.outside⟩

theorem prepare_step (current : Holds schema space mem row s slots) (sound : Sound m s)
    (paired : Paired vs row m b base) :
    ∃ pre, Holds schema space mem row pre slots ∧ Realizes space vs m s b base pre := by
  induction paired generalizing s slots with
  | plain eq => exact ⟨s,current,plain sound eq⟩
  | word l r => exact ⟨s,current,cached sound l r⟩
  | «omit» l r ok => exact ⟨s,current,elided sound ok l r⟩
  | guarded miss hit legal direct ihCold ihHot =>
    rcases firstLap current legal direct with cold | ⟨_,hot,ready⟩
    · obtain ⟨pre,holds,realizes⟩ := ihCold current .outside
      refine ⟨pre,holds,?_⟩
      intro pt run_
      obtain ⟨pt',ran,same,mode,inside,sound⟩ := realizes pt run_
      exact ⟨pt',by simp [Block.execute,cold,ran],same,mode,by simp [edges,inside],sound⟩
    · obtain ⟨pre,holds,realizes⟩ := ihHot current ready
      refine ⟨pre,holds,?_⟩
      intro pt run_
      obtain ⟨pt',ran,same,mode,inside,sound⟩ := realizes pt run_
      have selected := legal.2.2.2.2.2.1
      exact ⟨pt',by simp [Block.execute,hot,ran],same,mode,by simp [edges,selected,inside],sound⟩
  | ordered legal visit targets =>
    rcases prepare current sound legal visit with cold | ⟨pre,ctx,exec,same,tested,ready⟩
    · exact ⟨s,current,fallback cold⟩
    · exact ⟨pre,same.holds current,hot exec legal targets tested ready⟩

end ViveProofs.ABI.Mapped.Bodies.Ordered
