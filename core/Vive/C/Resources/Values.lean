-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Execute

/-! The descriptor contents and ordered pointer trace required
after a resource value leaves its physical storage. -/
namespace Vive.C.Resources

mutual
/-- A consumed cell is vacant. Its raw pointer words may contain a parent link. -/
def Payload.cleared : Payload → Payload
  | .nullCell => .nullCell
  | .niche key fields =>
    if (Payload.aggregate fields).address? key = some none then .niche key fields
    else .niche key fields.cleared
  | .raw bytes => .raw bytes
  | .vacant => .vacant
  | .cell .. => .vacant
  | .storage s _ => .storage s.cleared .nil
  | .word n => .word n
  | .owner _ => .owner .empty
  | .aggregate xs => .aggregate xs.cleared
  | .tagged tag start xs => .tagged tag start xs.cleared

def Payloads.cleared : Payloads → Payloads
  | .nil => .nil
  | .cons x xs => .cons x.cleared xs.cleared
end

def Storage.snapshot (s : Storage) (xs : List Payload) := adjusted Payload.cleared s.mask xs
def Storage.released (s : Storage) (xs : List Payload) := Release.storage s.allocation (s.snapshot xs)

def join (xs : List Trace) : Trace := xs.foldr (fun x more => more ++ x) []

mutual
def Payload.trace : Payload → Trace
  | .niche key fields => if (Payload.aggregate fields).address? key = some none then [] else join fields.traces
  | .nullCell | .raw .. | .vacant | .word _ => []
  | .owner b => [.owner b]
  | .aggregate xs | .tagged _ _ xs => join xs.traces
  | .cell ptr x => x.trace ++ [.storage ⟨some ptr,1⟩ [x.cleared]]
  | .storage s xs => join (s.select xs.traces) ++ [s.released xs.toList]

def Payloads.traces : Payloads → List Trace
  | .nil => []
  | .cons x xs => x.trace :: xs.traces
end

theorem Payloads.ofList_traces (xs : List Payload) : (Payloads.ofList xs).traces = xs.map Payload.trace := by
  induction xs <;> simp_all [ofList,traces]

def collect (xs : List Payload) : Trace := join (xs.map Payload.trace)

@[simp] theorem Payload.pack_cleared (xs : List Payload) : (Payload.pack xs).cleared = Payload.pack (xs.map Payload.cleared) := by
  have same : (Payloads.ofList xs).cleared = Payloads.ofList (xs.map Payload.cleared) := by
    induction xs <;> simp_all [Payloads.ofList,Payloads.cleared]
  exact congrArg Payload.aggregate same

@[simp] theorem Payload.pack_trace (xs : List Payload) : (Payload.pack xs).trace = collect xs := by
  simp [pack,trace,Payloads.ofList_traces,collect]

@[simp] theorem Payload.storage_trace (s : Storage) (xs : List Payload) :
    (Payload.storage s (.ofList xs)).trace = collect (s.select xs) ++ [s.released xs] := by
  simp [trace,Payloads.ofList_traces,collect,s.select_map]

end Vive.C.Resources
