# std.vector contraction qualification draft

Source-first scratch only. No compiler/profile/ABI/stdlib change is proposed.
Root owns actual Source/Core validation, freezing and all execution. No targets,
prepares, builds, tracked/Git changes or board/network actions by this helper.

application.vive imports the existing production std.vector. It fills bounded
[1,2,3], calls shrink_to_fit or shrink_to, observes the unchanged live sequence
through all actual pops and its drained count, then explicitly releases. Inputs
are count0..3,capacity0..5,mode0..3,guardBool. Mode0 is fit; mode1 minimum1; mode2
minimum4; mode3 minimumUINT64MAX. Four scalar inputs/four Report words preserve
the previous native calling shape. Raw guard runs after successful contraction,
before any drain, so cleanup must release storage with its live prefix intact.
No len/capacity borrow connector or Source capacity query is invented.

observer.c is NEW and SEPARATE. Existing collections/vector/observer.c stays
byte-identical (SHA25637812484fe7c16801434cda4c21a418d681e7b69f7b8b666e044ce50f2f5f526).
The new allocator always allocates fresh storage for nonzero realloc requests,
forces pointer relocation on success, and copies EXACTLY min(old_bytes,new_bytes).
Old storage is freed only after a successful allocation/copy. Failed resize copies
and frees nothing. Initial allocations have old_bytes0/copied_bytes0; contraction
and growth both use the same bounded rule. Requests, old/new/copied byte counts,
accepted booleans, allocations/releases/live blocks and ACTUAL four raw output
words are printed. Sentinels are additionally asserted on raw false exits. No
fixture outputs or allocation model enter the observer. Only input denied-attempt
selects the one allocation failure. Original low-level Reference observer is
reused unchanged for full values/custody/attempt counts.

Primary source rules, frozen in ORIGINS.json:

- Native vv_buffer_shrink_target keeps old capacity if floor>=cap; otherwise
  max(live length,floor). Equal target is no-op. Zero target frees directly,
  without calling realloc or creating an allocation attempt. Positive reduction
  calls realloc(target*stride); refusal preserves the original buffer.
- Reference shrink uses max(live length,floor), no-ops when old<=target, and its
  request0 never increments attempts or denies. Shrink-to-fit supplies floor0.
- Word stride is8 bytes. New event arrays are old_bytes,new_bytes,copied_bytes,
  accepted; initial allocations are included because native buffer.init uses
  realloc(NULL,...). Direct zero-target frees produce NO resize event.

Eight independent literal histories in compact CASES.json cover zero-empty fit,
reserved-empty fit/direct free, already-fitted no-op, floor4 above live length,
floorMAX above old capacity/no-op, denied positive contraction, growth followed
by fit, and selected raw trap after contraction. Native full output/request/
resize-event/free/live tuples and Reference status/words/attempts/held0/faultNone
are authored before targets. Expected words preserve every returned live value
with a position-sensitive base257 encoding and actual drained count. Selected
raw contents are not published or counted as observed; raw sentinels/cleanup are.
No new allocation is claimed for empty or no-op shrinking. No acquisition-denial,
arbitrary full-word element, Source capacity/ref/address/finalizer-order or
exhaustive allocator guarantee is claimed by these eight cases.

ORIGINS.json pins seven actual production/runtime/Reference/original-observer
sources at d8081e84e80f4ad0cec78ae0825148475480b87e plus draft app/observer/case
hashes. No actual target outputs were used. Source/body snapshots and independent
case values are separate from physical allocator observations. A future focused
receiver can reuse the previous18-command engine after exact new observer/schema
adaptation:16 Reference/32 native observations, two maps and four owned ELF hosts.
Do not drop raw_words from comparison: this new observer prints them. Those are
forecasts, not qualified results. No broad audit/archive/performance campaign.

Static ASCII/JSON/sequence/resize-copy/count/source-snapshot checks exit0. No C
compile or target ran. Suggested commit:
test(stdlib): qualify word-vector contraction lifecycles
