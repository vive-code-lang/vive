-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry
import ViveProofs.ABI.Tuple.Packet

/-! Fresh words in the public report follow the selected procedure's
output names. The read-only profile preserves the original byte
regions and acquires no owned allocations. -/
namespace ViveProofs.ABI.Mapped.Host
open Vive.Core Reference
open ViveProofs.HostEntry (Initial Reported resultValues)
open Vive.Compiler.Correspondence.Lexical (Packet)

def fields (d : Proc) := (vacantParams d.args.zipIdx).filter (fun (s,_) => d.liveOnExit true s)

def InOrder (d : Proc) (n k : Nat) :=
  (fields d).map Prod.snd = (List.range k).map (n+·)

instance : Decidable (InOrder d n k) := by unfold InOrder; infer_instance

def packet (r : RunReport) : Option Packet :=
  if r.ok then some (r.outputs.map Prod.snd) else none

def regions (xs : List HostInput) := ((ViveProofs.HostEntry.emitted xs).map (·.data)).toArray

def report (b : Bool) (xs : List (String × UInt64)) : RunReport :=
  ⟨b,xs,0,0,#[],0,none⟩

def Clean (r : RunReport) := r = report r.ok r.outputs

private def named (d : Proc) (slots : Slots) := (fields d).map fun (v,i) => (v.name,Tuple.word slots i)

private theorem map_values {f : α → Result β} {g : α → β} {xs : List α} (same : ∀ x ∈ xs, f x = .ok (g x)) :
    xs.mapM f = .ok (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (fun x h => same x (.tail _ h))
    rw [List.mapM_cons,same a (.head _),tail]
    rfl

private theorem values (order : InOrder d n k) (done : Tuple.Complete n k slots) :
    resultValues d slots = .ok (named d slots) := by
  apply map_values
  rintro ⟨s,i⟩ member
  have pos : i ∈ (fields d).map Prod.snd := List.mem_map_of_mem member
  rw [order] at pos
  obtain ⟨j,jmem,rfl⟩ := List.mem_map.mp pos
  have slot := done _ (List.mem_range.mp jmem)
  simp [readInteger,liveAt,slot,bind,Except.bind,pure,Except.pure]

private theorem output (order : InOrder d n k) :
    packet (report true (named d slots)) = Tuple.answer n k true slots := by
  have eq := congrArg (List.map (Tuple.word slots)) order
  simpa [packet,report,named,Tuple.answer,List.map_map,Function.comp_def] using eq

private theorem drop (a b : Array α) : (a ++ b).drop a.size = b := by
  simp [Nat.add_sub_cancel_left]

private theorem reported (init : Initial g d xs args m)
    (status : ViveProofs.HostEntry.Status d stop b names none) :
    Reported g d stop m (report b names) (regions xs) := by
  obtain ⟨added,bound,rfl⟩ := init
  refine ⟨status,rfl,rfl,rfl,rfl,?_⟩
  have tail := drop (g.byteData.map ByteArray.mk) added
  rw [Array.size_map] at tail
  simpa only [regions,← bound.emitted,Array.toArray_toList] using tail.symm

theorem reported_packet (init : Initial g d xs args m) (order : InOrder d n k) (done : b = true → Tuple.Complete n k slots) :
    ∃ r, Reported g d (.returned b slots) m r (regions xs) ∧ Clean r ∧ packet r = Tuple.answer n k b slots := by
  cases b with
  | false => exact ⟨report false [],reported init .refusal,rfl,rfl⟩
  | true => exact ⟨_,reported init (.success (values order (done rfl))),rfl,output order⟩

end ViveProofs.ABI.Mapped.Host
