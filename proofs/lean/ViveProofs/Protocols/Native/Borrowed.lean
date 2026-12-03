-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Emission

/-! Both borrowed Rust entry points call the selected worker under
    the same cancellation scope, including the specialized projection. -/
namespace ViveProofs.Protocols.Native

open Vive.Core
open Vive.Core.Native

/-- The layout variant is emitted for a projection with known member shapes. -/
def genericOnly (m : Module) (req : BorrowedABI.Request) :=
  let schema := m.layout.hostViews
  (Vive.HostView.memberShapes schema (req.members.filter fun member => schema.any (·.name == member.record))).isEmpty

theorem both_entries (built : BorrowedABI.render m q symbol req true = .ok w) :
    ∃ front initial layout attr args yes no,
      let ty := "struct " ++ (symbol ++ "_result")
      let body := BorrowedABI.region attr (call (m.symbol q.decl.name) args) ty yes no
      let tail := [Mask.render (Mask.parent ("(" ++ ty ++ "){0}") "reply" body), "}"]
      w.code = String.intercalate "\n" (front ++ (initial ++ tail) ++
        (if genericOnly m req then [] else layout ++ tail)) := by
  unfold BorrowedABI.render at built
  obtain ⟨_,_,built⟩ := Result.bind_ok built
  cases built
  exact ⟨_,_,_,_,_,_,_,rfl⟩

theorem borrowed_issued (built : BorrowedABI.render m q symbol req true = .ok w) :
    Enclosed (m.symbol q.decl.name) w.code := by
  obtain ⟨front,init,layout,attr,args,yes,no,code⟩ := both_entries built
  rw [code]
  apply borrowed_tail (attr := attr) (args := args) (ty := "struct " ++ (symbol ++ "_result")) (yes := yes) (no := no)
  simp [BorrowedABI.finish]

end ViveProofs.Protocols.Native
