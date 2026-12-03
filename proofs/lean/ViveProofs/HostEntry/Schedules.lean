-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Schedules.Plans

/-! # Schedule independence for a public source entry

    The reader first tries an instruction-level independence proof
    for arbitrary inputs. For a nullary entry it can also compare all
    reachable results within the caller's exploration budget. Both
    paths prove the same statement about the compiled host runner. -/
namespace ViveProofs.HostEntry.Schedules
open Vive.Core
open Concurrency.Decisions (Budget)

structure Certificate (p : Checked) (name : String) where
  entry : Entry
  made : prepareHostEntry p name = .ok entry
  agrees : HostProducts p.records → ∀ inputs policy, Agreement p name inputs policy

def certify (p : Checked) (name : String) (budget : Budget) : Result (Certificate p name) :=
  match made : prepareHostEntry p name with
  | .error why => .error why
  | .ok e =>
    match Confluence.select p name with
    | .ok sel => .ok ⟨e,made,fun forms _ _ => statically sel made forms⟩
    | .error why => do
      if e.proc.decl.args.any Slot.live then throw why
      let c ← Decisions.certify p name [] budget
      return ⟨e,made,fun _ _ _ => decided c⟩

theorem Certificate.files {files : Vive.Source.Files} (c : Certificate p name) (lowered : Vive.Compiler.fromFiles files = .ok p) :
    ∀ inputs policy, Agreement p name inputs policy := c.agrees (file_products lowered)

theorem Certificate.source {text : String} (c : Certificate p name) (lowered : Vive.Compiler.fromSource text = .ok p) :
    ∀ inputs policy, Agreement p name inputs policy := c.agrees (source_products lowered)

def Verified (files : Vive.Source.Files) (name : String) :=
  ∃ p e, Vive.Compiler.fromFiles files = .ok p ∧ prepareHostEntry p name = .ok e ∧ ∀ xs policy, Agreement p name xs policy

def certifyFiles (files : Vive.Source.Files) (name : String) (budget : Budget) : Result (PLift (Verified files name)) :=
  match h : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok p => do
    let c ← certify p name budget
    return ⟨p,c.entry,h,c.made,c.files h⟩

end ViveProofs.HostEntry.Schedules
