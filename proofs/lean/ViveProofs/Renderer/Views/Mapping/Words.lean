-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Kernel
import ViveProofs.Renderer.Views.Mapping.Preserve

/-! A scalar element worker preserves the word type of every initialized
    argument even when it overwrites a pointer parameter. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping

private theorem guarded {g : Guarded} (h : Present s i) (ret : handled g vars s = some (ok,out)) :
    Present out i := by
  obtain ⟨v,_,rv⟩ := Option.bind_eq_some.mp ret
  cases v
  · obtain ⟨_,next,eq⟩ := Option.bind_eq_some.mp rv
    obtain ⟨_,_,write⟩ := Option.bind_eq_some.mp next
    cases Option.some.inj eq
    exact stored h write
  · cases Option.some.inj rv
    exact h

theorem word {t : Tree} (h : Present s i) (done : (t.apply vars s).result = some (ok,out)) : Present out i := by
  induction t generalizing s vars i ok out with
  | ret _ => cases done; exact h
  | jump _ ih => exact ih h done
  | assign p e _ ih =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · rename_i vals wrote
      obtain ⟨v,_,upd⟩ := Option.bind_eq_some.mp wrote
      exact ih (stored h upd) done
  | branch _ _ _ l r =>
    simp only [Tree.apply] at done
    split at done
    · contradiction
    · exact l h done
    · exact r h done
  | fixed script code ih =>
    simp only [Tree.apply,Timed.bind] at done
    split at done
    · contradiction
    · exact ih (fixedWord h (by assumption)) done
  | guard_ g _ _ yes no =>
    cases read : handled g vars s with
    | none => simp [Tree.apply,read,Timed.invalid] at done
    | some v =>
      obtain ⟨edge,changed⟩ := v
      have seen := guarded h read
      cases edge <;> simp only [Tree.apply,read,Timed.next] at done
      · exact no seen done
      · exact yes seen done
  | call c body y n inner yes no =>
    cases load : c.load vars s with
    | none => simp [Tree.apply,load,Timed.invalid] at done
    | some child =>
      cases reply : (body.apply c.worker.vars child).result with
      | none => simp [Tree.apply,load,Timed.bind,reply,Timed.next] at done
      | some pair =>
        obtain ⟨edge,ret⟩ := pair
        have kept := restore_word c load h (fun _ src => inner src reply)
        cases edge <;> simp only [Tree.apply,load,Timed.bind,reply,Timed.next,Timed.charge,Bool.false_eq_true,if_true,if_false] at done
        · exact no kept done
        · exact yes kept done

theorem first {k : Kernel find} (ret : (k.invoke x cap).result = some (ok,out)) : Present out 0 := by
  apply word _ ret
  refine ⟨x,?_⟩
  cases cap <;> simp [initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

theorem second {k : Kernel find} (ret : (k.invoke x (some y)).result = some (ok,out)) : Present out 1 := by
  apply word _ ret
  refine ⟨y,?_⟩
  simp [initial,arguments,readWord,inherit,Value.inherit,Array.getElem?_append]

end ViveProofs.Renderer.Views.Mapping
