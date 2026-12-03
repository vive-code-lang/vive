-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Provider.Calls.Instruction

/-! Read a compiler-issued call policy and check the physical
    prerequisites of its stronger execution claims. -/
namespace Vive.Core.Reference.Provider.Calls

def localCode (p : Checked) := p.procs.all fun q => q.code.isEmpty || (q.decl.nativeLeaf.isNone && !q.decl.isMethod)

theorem localCode_iff : localCode p ↔ LocalCode p := by
  simp only [localCode,LocalCode,List.all_eq_true,Bool.or_eq_true]
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  cases h : q.code.isEmpty
  · have pos : 0 < q.code.size := Nat.pos_of_ne_zero (by intro z; simp [Array.isEmpty,z] at h)
    simp [pos,CheckedProc.LocalBody]
  · have nil := Array.isEmpty_iff.mp h
    simp [nil]

private def imported (d : Proc) := d.nativeLeaf.any fun | .linked _ => true | _ => false

def unlinked (p : Checked) (r : CallRestrictions) :=
  p.procs.all fun q => r.blocked.contains q.decl.name || !imported q.decl

theorem no_imports (h : unlinked p r) : Unlinked p r := by
  intro q member accept w eq
  have got := List.all_eq_true.mp h q member
  have outside : r.blocked.contains q.decl.name = false := by simpa [allows,Std.HashSet.mem_iff_contains] using accept
  simp [outside,imported,eq] at got

private def clean (q : CheckedProc) :=
  !q.excludesExplicitFault || q.reachable.toOption.any (fun rows => rows.all (fun row => !(row.1 matches .fault)))

def discharges (p : Checked) (r : CallRestrictions) :=
  p.procs.all fun q => r.blocked.contains q.decl.name || clean q

theorem resolved (code : LocalCode p) (h : discharges p r) : Resolved p r := by
  intro q mem accept claimed pc prior fault
  have ok := List.all_eq_true.mp h q mem
  have outside : r.blocked.contains q.decl.name = false := by simpa [allows,Std.HashSet.mem_iff_contains] using accept
  cases rows : q.reachable with
  | error e => simp [clean,claimed,outside,rows,Except.toOption] at ok
  | ok xs =>
    simp only [outside,Bool.false_or,clean,claimed,Bool.not_true,rows,Except.toOption,Option.any_some] at ok
    have bound := (Array.getElem?_eq_some_iff.mp fault).1
    have seen := (CheckedProc.reachable_iff rows).mpr ⟨code _ mem (by omega),prior,fault⟩
    have impossible := List.all_eq_true.mp ok _ seen
    cases impossible

structure Selection (p : Checked) (root : String) (policy : CallPolicy) where
  restrictions : CallRestrictions
  concrete : p.methods = []
  derived : p.callRestrictions [] policy = .ok restrictions
  code : LocalCode p
  allowed : allows restrictions root

theorem Selection.closed (s : Selection p root policy) : s.restrictions.Closed policy p.procs :=
  Checked.callPolicy_closed s.concrete s.derived

def selectWith? {p : Checked} (root : String) (derived : p.callRestrictions [] policy = .ok r) :
    Option (Selection p root policy) :=
  if h : p.methods.isEmpty ∧ localCode p ∧ root ∉ r.blocked then
    some ⟨r,by simpa using h.1,derived,localCode_iff.mp h.2.1,h.2.2⟩
  else none

def select? (p : Checked) (root : String) (policy : CallPolicy) : Option (Selection p root policy) :=
  match derived : p.callRestrictions [] policy with
  | .error _ => none
  | .ok _ => selectWith? root derived

theorem Selection.prefix_ (s : Selection p root kind) (found : p.findProc? root = some q)
    (path : Prefix p policy oracle q args m h f stack mem k) :
    Active p (allows s.restrictions) f.proc f.pc ∧
      ∀ ins, f.proc.code[f.pc]? = some ins → Calls.allowed f.proc kind ins :=
  ⟨active s.code (policy_closed s.closed) found s.allowed path,
   fun _ atPC => instruction s.code s.closed found s.allowed path atPC⟩

theorem Selection.ordinary (s : Selection p root kind) (found : p.findProc? root = some q)
    (clear : discharges p s.restrictions)
    (run : Execution p policy oracle (Machine.frame q args) [] m h stop mem k) :
    ∃ ok out, stop = .returned ok out :=
  ordinary_exit s.code s.closed found s.allowed (resolved s.code clear) run

theorem Selection.isolated (s : Selection p root .isolated) (found : p.findProc? root = some q)
    (plain : unlinked p s.restrictions) :
    Execution p policy oracle (Machine.frame q args) [] m h stop mem k ↔
      k = h ∧ ∃ fuel, Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,mem) :=
  isolated_iff s.code (no_imports plain) s.closed found s.allowed

end Vive.Core.Reference.Provider.Calls
