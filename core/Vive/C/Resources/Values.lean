-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Execute

/-! The descriptor contents and ordered pointer trace required
after a resource value leaves its physical storage. -/
namespace Vive.C.Resources

mutual
def Payload.cleared : Payload → Payload
  | .word n => .word n
  | .owner _ => .owner .empty
  | .aggregate xs => .aggregate xs.cleared

def Payloads.cleared : Payloads → Payloads
  | .nil => .nil
  | .cons x xs => .cons x.cleared xs.cleared
end

mutual
def Payload.trace : Payload → Trace
  | .word _ => []
  | .owner b => [b]
  | .aggregate xs => xs.trace

def Payloads.trace : Payloads → Trace
  | .nil => []
  | .cons x xs => xs.trace ++ x.trace
end

def collect (xs : List Payload) : Trace := xs.foldr (fun x more => more ++ x.trace) []

@[simp] theorem Payload.pack_cleared (xs : List Payload) : (Payload.pack xs).cleared = Payload.pack (xs.map Payload.cleared) := by
  have same : (Payloads.ofList xs).cleared = Payloads.ofList (xs.map Payload.cleared) := by
    induction xs <;> simp_all [Payloads.ofList,Payloads.cleared]
  exact congrArg Payload.aggregate same

@[simp] theorem Payload.pack_trace (xs : List Payload) : (Payload.pack xs).trace = collect xs := by
  change (Payloads.ofList xs).trace = _
  induction xs <;> simp_all [collect,Payloads.ofList,Payloads.trace]

end Vive.C.Resources
