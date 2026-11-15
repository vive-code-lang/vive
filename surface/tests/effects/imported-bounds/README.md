# Imported public effect bounds regression

S-EFFECT-001 makes public omission and explicit `!{}` pure upper bounds. A
public relay calling a leaf declared `!{spawn}` must itself declare spawn,
even when the leaf's current body only returns its argument. Import linking
must retain that original public bound when normalizing helper visibility.
The importing entry's own spawn authority does not repair an invalid library.

Root's saved before.json records standalone lib rejection S_EFFECT/exit2 but
imported entry admission0, with no Core admission. That is the confirmed defect,
not an expected pass. The new readable fixture pair is equivalent to those
original scratch actors; these exact new bytes have not been executed.

The compact table independently requires both base sources to reject. Explicit
spawn on public relay admits; a genuinely private inferred relay behind an
explicit public wrapper also admits. Explicit empty relay rejects, and a valid
spawn-requiring library still rejects a public importer that omits authority.
Each control starts from the two base files, applies its listed patches in order,
and checks the listed source independently. No private helper is directly imported.

This preserves existing effect syntax, transitive requirements and private
inference. It adds no runtime operation, spawn execution, general effect system,
capability, performance or proof claim. No compiler/tests/builds ran for this packet.
