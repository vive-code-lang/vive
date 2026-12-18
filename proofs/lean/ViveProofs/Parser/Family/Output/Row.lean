-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Output.Copy
import ViveProofs.Parser.Family.Assembly.Literal
import ViveProofs.Parser.Family.Collection.Origin

/-! Each copied row uses the original member index, defining file
    and environment. An imported member points into the provider's
    template; a static row points into the selecting file. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (StaticBlock ExpandedRow)
open Vive.Surface.Frame.DeclarationFamily (Use)
open Vive.Surface.Frame.Substitution (environment)
open Collection (site Origin)

namespace Output

def SelectedRow (path : String) (b : StaticBlock) (vs : Array String) (i : Nat) (row : ExpandedRow) :=
  Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody b.body.rows i) path (b.body.slot i (environment b.family.names vs)) b.body.rows[i]! b.body.indent (Vive.Surface.Frame.Assembly.bindings b.body.literal i (environment b.family.names vs)) "" (b.body.workers.get[i]?.bind (·.schema?)) (.ok row)

def NamedRow (use : Use) (pad : String) (which : Option Vive.Surface.Frame.FamilyInstance) (i : Nat) (row : ExpandedRow) :=
  let d := use.family
  Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody d.body i) d.file (Collection.callSite d i use.keys use.bindings use.privateRoots which) d.body[i]! d.indent (Vive.Surface.Frame.Assembly.bindings d.literal i use.bindings) pad (d.locals.workers[i]?.bind (·.schema?)) (.ok row)

theorem selected_row : Reader (fun i => b.body.expandRow path i (environment b.family.names vs)) (SelectedRow path b vs) :=
  fun _ _ => Assembly.issued_iff

theorem named_row : Reader (fun i => use.family.expandRow i use.bindings pad use.keys use.privateRoots which) (NamedRow use pad which) :=
  fun _ _ => Assembly.issued_iff

theorem SelectedRow.origin (h : SelectedRow path b vs i out) :
    out.origin.file = none ∧ out.origin.number = b.body.first + i + 1 :=
  Assembly.Issued.origin h

theorem NamedRow.origin (h : NamedRow use pad which i out) :
    out.origin.file = some use.family.file ∧ out.origin.number = use.family.firstLine+i :=
  Assembly.Issued.origin h

theorem SelectedRow.plan (h : SelectedRow path b vs i out) (live : i < b.body.rows.size) :
    Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody b.body.rows i) path (b.body.slot i (environment b.family.names vs)) b.body.rows[i] b.body.indent (Vive.Surface.Frame.Assembly.bindings b.body.literal i (environment b.family.names vs)) "" (b.body.workers.get[i]?.bind (·.schema?)) (.ok out) := by
  unfold SelectedRow at h
  rw [getElem!_pos b.body.rows i live] at h
  exact h

theorem NamedRow.plan (h : NamedRow use pad which i out) (source : Origin path file key use.family) (live : i < use.family.body.size) :
    Assembly.Issued (fun _ => Vive.Surface.Frame.workerBody use.family.body i) path (Collection.callSite use.family i use.keys use.bindings use.privateRoots which) use.family.body[i] use.family.indent (Vive.Surface.Frame.Assembly.bindings use.family.literal i use.bindings) pad (use.family.locals.workers[i]?.bind (·.schema?)) (.ok out) :=
  (source.render_iff live).mp ((named_row ..).mpr h)

def Instance (use : Use) (pad : String) (which : Option Vive.Surface.Frame.FamilyInstance) := Each (NamedRow use pad which) 0 use.family.body.size

def Item (path : String) (b : StaticBlock) (vs : Array String) := Each (SelectedRow path b vs) 0 b.body.rows.size

end Output

end ViveProofs.Parser.Family
