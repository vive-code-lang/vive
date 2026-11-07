# Manual interface source review — no correction

Shahzad/CoreControl. The frozen expected-interfaces.json is
5014cfbd8478cce159be5706623968991df1ae6a; its manifest is
c53993ddb6065d4f64764c3a6b753b30ce4cd50f. The following checks use only
literal source headers and the declaration contract, with no query feedback.

Independent header-based masks (entry,ok,err):

| Provider formal | Expected |
| --- | --- |
| open_reader.resource | false,true,false |
| open_reader.data | false,true,true |
| read_reader.resource | true,true,true |
| read_reader.data | false,true,true |
| close_reader.resource | true,false,false |
| close_reader.data | false,true,true |

Both full interface editions carry these same imported declarations. Public
val work_code/wide/code formals are live on entry/both exits with valueInput:true;
tag/payload are vacant initially and on err, live on ok. Private settle consumes
h on both exits while preserving its val kind/value; unwind consumes h and has
no outputs; worker preserves its val input. The checked declaration contract in
core/spec/SPEC.md explicitly describes val source-name/occupancy preservation.

Default public procedure order is main fallback_trap,run then imported
open_reader,read_reader,close_reader; shadow has run then those imports. This
follows the documented entry-first/depth-first module visitation and textual
order. The three local helpers are private and belong only to their separately
labeled mask obligations, not default-public rows. Reader is the imported
opaque resource: resource=true, hostOwned=false, fields=[], constructible=false,
params=[], anchor=null. No fields/owner values cross the public word Result2 ABI.

These are source/spec checks of manual expectations, not an actual interface
query, parse/admission or ABI result. No program/provider/interface/manifest was
changed, no language tool ran, and all six Core units remain unrun. Root selects
the coherent actual build, complete queries and later runtime gates.
