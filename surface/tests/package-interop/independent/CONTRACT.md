# Independent mixed-package semantic cases

Run `./dev check packages --match mixed_oracle.py` from the repository root.
The [receiver](../../../../core/tests/integration/packages/oracle_receiver.py)
builds [the shared interface](api.vive) with [Surface](policy.vive) and
[Core](poke.vive) bodies. It compares the original [12 expected results](CASES.json)
with Reference observations and words written through native result pointers.
An ordinary `Result.Err` is a successful value. A refused conversion leaves the
pointers unchanged. A worker can call a checked Core provider with the required
authority. The [task client](../../../../core/tests/integration/packages/scopes/tasks.vive)
exercises this rule and both exits of a shared function.

## Original proposal

These notes describe the [draft sources](https://github.com/vive-code-lang/vive/tree/909abda2d8ebb2e030e574c51fc78ad12e47ee42/surface/tests/package-interop/independent).

UNEXECUTED planning packet, Shahzad/InteropCases. Frozen manual semantic packet; proposed syntax is not an admission claim. Design
source: docs/research/surface-core-interop.md at e85dd249b5bd503bb8878d927e1f218327aa2453,
read through its Git object before it was merged locally. The three
requested Discord seam/ownership messages were read. Jeff/InteropDesign owns
package_contracts.py and package_bodies.py. No implementation, targets or builds ran.

The proposed api/policy files use the design's implements/exits spellings, not a
claim that today's local parser accepts them. Confirm the peer's contract reader
before adapting file wiring; preserve the manual values and semantic distinctions.

* Default Result returns Core ok with tag/payload: ordinary Err0 is true[1,0].
  Small(3) failure instead follows checked failure with no published result.
* Split Accepted/Refused consume the two ordinary Core exits. The safe split body
  returns constant Accepted2 or Refused0. observe_split maps them to successful
  scalar102/200. A potentially trapping Small(x) split body must be rejected;
  mapping its trap to Refused0 loses a third meaning and is not an error policy.
* Refinements are required facts: Core words2/3 are not Bool/Small merely because
  a declaration names those types. Default checked conversions may fail on their
  existing failure path. Split exits with no separate checked-failure meaning may
  not turn a refinement failure into their application constructor. An optional
  optimizer/range/effect summary is not required proof. Explicit Core guards or
  checked lowering are valid only on an available failure path.
* p.Small and q.Small retain distinct declaration origins despite equal0..2.
  Explicit q.Small(x) is a conversion; returning p.Small directly as q.Small is
  not. Value actuals preserve snapshots even if a Core body changes its formals:
  poke(x,x) at x3 must produce73, and caller result73*10+original3 must be733.
* Reuse the five existing imported-bounds cases unchanged. Public omission/!{}
  remain upper bounds after link visibility normalization, while genuinely private
  relay inference survives behind an explicit public wrapper. Private file helpers
  stay inaccessible through qualified lookup. Empty optional Core summaries do
  not make an imported Core call eligible for closed Source task-worker purity.

When the peer implementation arrives: freeze these values first; use its actual
ModuleContract.read(module,source,filename), then package_bodies.lower(contract,
files,imports,core_names). Bind calls through returned Callable.symbol values;
obtain core_names and physical contracts from the driver, never guessed labels.
Check negative bodies/effects normally and under -O before runtime. Resolve an
actual package with the peer's maintained CLI fixture; use no invented flags.
Run admitted ordinary observers in Core Reference and actual generated pointer/
value-header native consumers. Invalid default results preserve pointer sentinels
and zero value-root words. Split Refused is observed through observe_split, not a
host wrapper assumed to publish Core err payloads. Keep returned application
values, checked failures and static rejection separate. Capture source spans,
logical origins, actual formal/exit live sets and compiler pin; no builds now.
Codegen/performance, objects, owners, records, views and general mixed worker
purity are separate gates. No observations, exact native ABI or theorem follows.
