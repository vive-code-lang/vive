# Fair independently handwritten Core control — proposed, unrun

This follows the sealed manual behavior packet. It uses the documented typed
Reader contract and the independently handwritten focused-edits control's Core
idioms, not generated Surface Core or observed lowering. No Core admission,
metadata query, Reference or native run was performed. The outline is not a
selected optimum or a promise that the first spelling passes admission.

Use the same declaring Reader provider and exact foreign controls. Core retains
an opaque Reader h on both read exits and consumes it on both close exits. A
single shared ordinary settle helper suffices for success, recovery and retained
primary-error paths. Supply kind 0/value for an intended success, or kind 1/primary
for the nonzero work error. The caller must establish the corresponding byte/code
bounds and closed kind. On close error, kind 1 keeps primary; kind 0 forwards close
error. Always validate selected Done = 0 / Code = 0..63 **after h is consumed**.

Intended helper source, informed and admission-unrun:

```vive
private proc settle in h:Reader val kind:word val work:word tag?:word payload?:word ok tag payload err -
  locals code:word
  call close_reader h code else close_error
  eq code 0 else failed
  set tag kind
  set payload work
  return ok
close_error:
  le code 63 else failed
  set tag 1
  eq kind 1 -> keep_primary publish_close
keep_primary:
  set payload work
  return ok
publish_close:
  set payload code
  return ok
failed:
  return err
end
```

The explicit `err -` keeps consumed h off the helper's trap exit; val inputs
retain as ordinary scalar snapshots. Core ok transports both encoded Source Ok
and Source Err (tag 0/1). Core err here models SourceTrap, not ordinary Err(0), and
requires independent fault/result evidence in the receiver. Do not add a Core
fault instruction or trust a boolean native failure as a complete trap classifier.

A separate tiny unwind tail handles an **already pending trap with h live**:
consume h through close_reader and converge both ordinary close exits on the
trap return, ignoring its payload. Do not route that call through settle's normal
Done/Code guards. Conversely settle's trap exit goes straight to the owner-free
trap return, never back to unwind. This is the crucial one-close distinction.

The complete intended algorithm can remain compact:

1. Public run validates work_code = 0..63 before any open. Acquire h; on refusal,
   validate and forward the open Code, without h or cleanup.
2. Read once. Validate its selected Byte/Code before entering either body; a bad
   payload goes to the live-owner unwind tail.
3. Read Ok(v): call settle(h,0,v) and publish its encoded result.
4. Read Err: choose kind 0 for work_code == 0, kind 1 otherwise; call the **same**
   settle(h,kind,work_code). Eq 0 proves the recovery payload is0. No second close
   or duplicate helper body is necessary.

The before-Core error path simply selects kind 1 even for work_code == 0. The after
path changes that local decision. Do not bloat the before program with unused
future options just to make the measured patch look smaller. Do not force Core
to mirror Surface's generated nesting, repeated guards or per-branch cleanup.

Full-source comparison must also include the equivalent public fallback_trap
(Wide0..255, with Code narrowing only on read refusal) and, for wrapper9, the
preserved final Ok(9) mapper. Core may factor genuinely common acquire/read/settle
logic with small explicit policy inputs, or retain short idiomatic entrypoints;
charge the actual complete bodies/provider used. It must not omit an unselected
public sibling that Source is charged for. The effect-free scalar-shadow block
may fold away in a Core neighbor: its actual scalar body, not an opaque signature,
justifies that simplification. Keep a wrong-word-for-Reader refusal control rather
than fabricating redundant Core scalar shadow work to equalize source length.

Static parity is limited and must be reported. Source names Byte/Code/Done and a
closed Result contract, proves its bounded single-owner profile and preserves
source-level declaration/lexical identities. Core word signatures alone do not
prove these refinements or an immutable authored index; explicit guards plus
these bodies establish only this concrete behavior. Core's typed slot/frame
admission can reject a scalar in place of Reader and an occupied/consumed owner
misuse, but a generic live-on-both-exits signature is not by itself an exact-owner
identity or a ban on replacement acquisitions. Both controls must keep the same
actual owner. Finite outputs cannot erase these static differences.

Freeze a complete handwritten before/after program and independent interface
expectations before actual checks. Qualify it directly through Core, complete
snapshots and the same histories/grants/typed Result transport; do not validate it
by equality with generated Surface Core. Source and Core must receive equally
focused real helper bodies, provider exits and Source/SSA frame information, plus
complete full-source controls. No runtime, proof, size or token win is predicted.
