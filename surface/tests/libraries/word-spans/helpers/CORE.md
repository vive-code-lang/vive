The handwritten Core baseline is frozen before Source bodies/compiler execution.
Its Source-helper models take already-live output carriers and retain them on
both ordinary exits. Concrete frame wrappers use `span.open`, call the helper,
drop the local child on either helper edge and propagate that same edge. An
unsuccessful open returns error with no child. The wrappers perform no provider
outcome decoding, tag selection, result fabrication or payload guarding.

The utility `geometry` has a separate vacant count output; it is not a Source
helper model. It snapshots no new source values and checks element geometry
before subtraction. Public controls initialize helper output carriers only when
needed and drop them before public trap returns. `ordered` completes its later
argument before the frame call. `nested` opens an outer frame, whose helper
checks and opens the relative inner frame; an inner geometry failure returns
through the outer frame's child-release error edge.

The named Reuse interpretation belongs to the caller, after frame_choose has
released its child. Encoded Result.Err0 is helper success, not a frame error.
The Packet echo preserves four input and four output words without inspecting
them inside the frame. Existing provider read/count bodies remain separate from
the Source-helper models; provider errors are handled only inside those models.

`CORE-CASES.json` supplies twelve normal rows and three separately labeled
controls, each with an independent `output_width` and all eight expected fields
for the existing `../SpanReference.lean` observer. The extra Q01 opening-failure
actor bypasses geometry intentionally and must publish no Bool result. It is
Core-only, not a sixteenth Source history. Native NULL-empty is separate in
CASES.json. Root runs real admission/Reference/native before Source execution;
static shape checks are not qualification. Preserve first failures and literal
oracles. No Fault cleanup, general lifetime or native theorem is claimed.
