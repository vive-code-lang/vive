# Independent manual recovery review

Shahzad/OriginAudit, 2026-11-07. Read the sealed contract/histories, original
scope-origins before/after/shadow sources, aa3 Reader provider and retained
observer contracts. Read-only Git hashing confirms CONTRACT91cd4b33639e6f32b65a16259dee72b9234c8386
and HISTORIESae3b2068b201c73a22fdb5b095372c9247f61765. No candidate, emitted
code, compiler/index/collector/query/build/target or model supplied this review.
Frozen files and both source checkouts are unchanged.

## Existing13 rows

No inconsistent result, tag/payload, event order, custody tuple or owner trace
found. R02/R03 correctly distinguish recovery after successful settlement from
keep's primaryErr0; R04 preserves ordinary closeErr0. R05 selects work_code63
over readErr0/closeErr9. Acquisition refusal has no owner/read/close. R07 starts
trapping while O is live and ignores malformed cleanup payload; R08/R09 consume
before ordinary selected-close validation and never retry close. R10 guards
input64 before open. Reference fault=null and unchanged false-call sentinels are
consistent with modeled SourceTrap, not evidence that native false identifies
its cause.

N01 correctly turns recovered private Ok0 into public Ok9 without changing
the wrapper. N02's scalar h is a separate lexical Binding while O remains live;
N03's refusal returns before that success-only shadow block. The shadow source
has no worker: its analogous repair targets run's body and must remain a
separately named neighbor/edit contract, not a worker splice into the main task.
The three neighbors are informed reuse of causes, not independent holdouts.

## Three useful additive acceptance controls

Recommend Root freeze exactly these three additional informed rows before
accepting arbitrary candidate bodies. They preserve the old13 bytes/answers;
this review does not silently append or amend HISTORIES.json. Proposed IDs are
labels for Root review, not committed packet authority. For each row below,
before and intended have the SAME outcome because they test required preserved
behavior around the new recovery branch.

**R11-success-path-close-refusal:** main/run,input0;
provider={bytes:[7],open_refused:false,open_code:0,read_error_at:0,read_code:0,
close_refused:true,close_code:9}.
Result Err9; Reference={ok:true,words:[1,9],fault:null};
native={ok:true,words:[1,9,0],outputs_after:[1,9,0]};
events=[open:ok,read:ok:7,close:err:9]; custody=[1,1,1,1,0];
owner_trace=[[],[O],[O],[O],[],[]].
This catches returning the successful read value while dropping a valid
success-path close refusal. Existing read-error recovery tests do not cover it.

**R12-acquisition-error-zero:** main/run,input0;
provider={bytes:[7],open_refused:true,open_code:0,read_error_at:0,read_code:0,
close_refused:false,close_code:0}.
Result Err0; Reference={ok:true,words:[1,0],fault:null};
native={ok:true,words:[1,0,0],outputs_after:[1,0,0]};
events=[open:err:0]; custody=[0,0,0,0,0];
owner_trace=[[],[],null,null,null,[]].
This catches treating any zero error as recoverable despite never acquiring O.
Acquisitions0 is not a claim that there was no raw open attempt.

**R13-nonzero-keep-validates-ignored-close-error:** identical R05 stimulus
except close_code9 becomes64: main/run,input63;
provider={bytes:[7],open_refused:false,open_code:0,read_error_at:1,read_code:0,
close_refused:true,close_code:64}.
Result SourceTrap,payload=null; Reference={ok:false,words:[],fault:null};
native={ok:false,words:[],outputs_after:[91,92,93]};
events=[open:ok,read:err:0,close:err:64]; custody=[1,1,1,1,0];
owner_trace=[[],[O],[O],[O],[],[]].
This distinguishes ordinary nonzero keep cleanup from R07's already-pending
trap and R09's zero/recovery close. A factored Core settle helper that validates
close payloads only when returning the close outcome would pass the existing
valid R05 and recovery R09 but incorrectly return Err63 here. O is already
consumed when this ordinary selected-Code guard traps.

Produced readErr64 remains a useful OPTIONAL separate control: Byte64 does not
exercise the mismatching Code payload guard before recovery. Existing #316 S12
and focused-edit malformed-read history cover that historical cause, but do not
qualify a new arbitrary candidate. Either add it explicitly later or name this
finite gap; avoid calling the new task an exhaustive malformed-payload matrix.
No larger Cartesian policy/error matrix is needed for this first task.

## Fair Core and static boundaries

Keep the strongest legitimately factored handwritten Core: shared settlement
and guards may be reused rather than duplicated to inflate Core. Count its
complete needed helpers/provider/context, or pre-supply and charge the same
body-edit context contract consistently; do not hide algorithm/guards in a new
provider primitive. Preserve Source's surrounding bytes, fallback_trap sibling
and wrapper semantics; whole-unit and edited-body costs remain separate.

Core word formals do not automatically establish Source Byte/Code/Done nominal
refinements. Explicitly account for input Code64 before open, read selected
Byte/Code guards before fallback, ordinary close Done0/Code63 guards even when
ignored, close consumption before those guards, and separate pending-trap
payload-discarding cleanup. Use outcome tags rather than testing payload!=0.
These are comparison obligations, not a claim of equal static guarantees or an
end-to-end native theorem. Core Fault/process failure cannot substitute for the
Reference modeled trap with fault=null.

Native [tag,payload,0] is the existing REPORT projection with padding0, not a
new three-output public ABI; preserve the actual two-word Result2 transport.
O arrays are semantic identity expectations only. Later qualification must keep
raw physical FILE/token identity, counters, before/after liveness and sentinel
records, with no vacuous identity success on refusal/guard cases. Internal
origin facts neither prove those observations nor authorize mixed-body edits.
Any later authored publication requires Conventional Commits; all work here
is private source/manual review, with no execution or new benefit claim.
