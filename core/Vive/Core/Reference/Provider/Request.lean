-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Call

/-! A native request is the actual call site, its prepared
    operands and its resolved binding. Both replay modes
    use the same preflight, before any host observation. -/
namespace Vive.Core.Reference.Provider.Replay

open Machine
variable {f : Frame}

structure Request (p : Checked) (f : Frame) where
  name : String
  types : List Ty
  positions : List Nat
  windows : List CallWindow
  yes : Nat
  no : Nat
  values : Slots
  parents : List (Nat × ByteView)
  callee : CheckedProc
  leaf : NativeLeaf
  site : f.proc.code[f.pc]? = some (.step (.call name types positions windows) yes no)
  prepared : prepareCall f.slots positions windows = .ok (some (values,parents))
  found : findProc p name = .ok callee
  native : callee.decl.nativeLeaf = some leaf

def request? (p : Checked) (f : Frame) : Option (Request p f) :=
  match site : f.proc.code[f.pc]? with
  | some (.step (.call name ts xs ws) yes no) =>
    match prepared : prepareCall f.slots xs ws, found : findProc p name with
    | .ok (some (args,parents)), .ok callee =>
      match native : callee.decl.nativeLeaf with
      | some leaf => some ⟨name,ts,xs,ws,yes,no,args,parents,callee,leaf,site,prepared,found,native⟩
      | none => none
    | _,_ => none
  | _ => none

def Request.continue_ (s : Request p f) (out : Effect) := resume f s.positions s.parents s.yes s.no out

theorem Request.selected (s : Request p f) : request? p f = some s := by
  cases s
  unfold request?
  repeat' first | rfl | contradiction | split | simp_all
  rename_i bad
  exact bad _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl

theorem Request.pending (s : Request p f) : ∃ e, Machine.advance p policy f stack m = .error e := by
  simp [Machine.advance,s.site,s.prepared,s.found,s.native,bind,Except.bind,throw]

inductive Instruction (p : Checked) (policy : RunPolicy) (f : Frame) (stack : List Continuation) (m : Memory) where
  | ordinary (next : Next) (ran : Machine.advance p policy f stack m = .ok next)
  | ask (req : Request p f)

def instruction (p : Checked) (policy : RunPolicy) (f : Frame) (stack : List Continuation) (m : Memory) :
    Result (Instruction p policy f stack m) :=
  match ran : Machine.advance p policy f stack m with
  | .ok next => .ok (.ordinary next ran)
  | .error error => match request? p f with
    | some query => .ok (.ask query)
    | none => .error error

theorem instruction_ordinary (ran : Machine.advance p policy f stack m = .ok next) :
    instruction p policy f stack m = .ok (.ordinary next ran) := by
  unfold instruction
  split <;> simp_all
  rename_i _ eq
  exact Except.ok.inj (eq.symm.trans ran)

theorem Request.instruction (s : Request p f) : instruction p policy f stack m = .ok (.ask s) := by
  obtain ⟨e,r⟩ := s.pending (policy := policy) (stack := stack) (m := m)
  unfold Replay.instruction
  split
  · simp_all
  · rw [s.selected]

end Vive.Core.Reference.Provider.Replay
