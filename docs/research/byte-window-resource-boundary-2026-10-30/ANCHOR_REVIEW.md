# Generic record and loan rules

All pointers refer to source `b8c1460222c4776a5280c7841e12f22d594476f2`. Library paths are relative to `core/`; compiler paths are relative to `core/Vive/Values/`. This is a manual source argument, with no checker or native execution.

## Private construction

`std/word_byte_window.vive:5` declares a private ordinary record without readable fields. The parser retains its defining origin and privacy marker (`Syntax.lean:120–132,158–160`). Normal loading canonicalizes source paths and loads each file once (`299–312`); duplicate record declarations are rejected (`349–363`). Calls require exact nominal types (`Check/CallAccess.lean:11–21`; `Check/Operands.lean:122–128`).

Both pack and unpack resolve through `fieldsFor` (`Check/Resolve.lean:129–139,201–202`). It requires defining-module opening authority, distinct transfer slots, the complete field count and exact field types. `Record.canOpenFrom` grants private opening only when procedure and record origins agree (`IR/Declarations.lean:131–137`). Importing the file does not grant that origin. Shared field projection also checks module authority or an explicit readable-field grant (`FieldProjection.lean:6–13`); this record grants none.

## Exact anchors

A slice anchor names the descriptor slot itself (`ScopedRecords.lean:12–25`). A single scoped slot declares one view of the required descriptor type. A formal's view must be a live incoming argument retained on both ordinary exits (`Check/SlotDeclarations.lean:5–11,57–70`).

Pack requires the declared parent view to be live and marks the record `.borrowed parent` (`Check/Effects.lean:110–127`). It does not inspect scalar fields as byte bounds. Unpack consumes this plain record and returns its fields (`129–142`), subject to the defining-module access check.

Move checks the source value against the destination's exact anchor (`Check/Effects.lean:94–104`). `ScopedRecords.checkSource` requires `.borrowed root`, rather than common ancestry or equal runtime coordinates (`ScopedRecords.lean:82–99`). Scoped calls require the actual record's anchor to equal the actual slice slot supplied for its formal view, check the live source state, and restore dependencies independently on success and refusal (`Check/Effects.lean:199–206,226–232`). Returns check liveness and declared loan state (`258–265`).

## Backing protection and children

`SlotState.retains/hasLoan` records immediate dependency edges (`Loans.lean:18–27`). A shared slice records its source dependency (`Check/Effects.lean:149–157`). The live record-to-slice edge and the slice's loan chain keep the backing protected (`Loans.lean:67–81`; `ScopedRecords.lean:90–99`).

`available` rejects live loans; `need` requires both liveness and availability (`Check/Effects.lean:68–80`). These guard move, drop and compaction open/close (`94–109`), owner and mutable-byte stores (`145–148`), buffer reserve/shrink, put/take/exchange/swap and copying (`167–188`). Slice replacement also checks availability/freshness. Passing an owner to an ordinary callee checks availability before updating either exit (`238–243`). The local `held_view_excludes_transfer` theorem covers drop, moves and slice rebinding (`246–256`); it is a per-frame model fact.

Existing certified operations on a disjoint mutable child use the narrower `availableIn` and `ChildLoans.allows` rules (`Check/Effects.lean:72–77`; `Check/ChildLoans.lean:6–28`). This does not grant whole-backing consumption or infer a byte partition from library fields.

The actual subwindow constructor repacks its parent before creating `WordByteWindow@words` (`std/word_byte_window.vive:35–46`). A child depends directly on `words`, so parent drop does not release the child's dependency. Further descendants retain the same anchor. Dropping the record consumes its two scalar fields; it owns no backing allocation (`Check/Effects.lean:109`; `IR/Declarations.lean:164–174`). The returned middle slice also declares `@words` (`std/word_byte_window.vive:115,129–132`).

## Escape and trust boundaries

`validTy` excludes scoped records from ordinary container elements and type arguments (`Check/Operands.lean:16–29`). Reference/slice referents are checked as stored types (`Check/Resolve.lean:337–342`). The explicit nested-position wrapper exception checks its own exact projection (`Check/Resolve.lean:73–78`; `Check/Effects.lean:39–49,125–141`); it does not erase this record's direct anchor.

No ordinary-source bypass was found in these paths. The argument assumes normal module origins and checked source. Same-module authors remain responsible for scalar bounds; fabricated embedding inputs and foreign/native lifetime contracts are separate. Native lowering and end-to-end execution are not established by this source review.
