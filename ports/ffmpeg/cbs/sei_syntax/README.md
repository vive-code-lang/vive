# Shared SEI wire syntax

SEI carries supplemental information inside AVC, HEVC and VVC streams. FFmpeg’s registered shared payload callbacks and public message and message-list readers and writers use the same checked Surface grammar.

[Payloads](payloads.vive) covers filler, registered and UUID-tagged user data, frame packing, picture hashes, mastering display, content light, transfer characteristics, ambient viewing, film grain, orientation and frame-field information. [Wire fields](fields.vive) describe coding, widths and ranges. [Messages](messages.vive) handles byte-extended type and size fields, constrained payload cursors, extension bits, unknown messages and the provisional write used to measure a message before emitting its size.

Native glue projects FFmpeg’s typed records and owns its cursor, observer and refcount APIs. Each codec registers its own codec-specific payload handlers alongside the shared ones. The [message ownership provider](../sei_messages/) handles lookup, insertion, removal and reference lifetimes in an access unit.

Enable `--enable-libvive-cbs-sei-syntax` when building FFmpeg. Run `python3 ports/ffmpeg/cbs/sei_syntax/check.py STOCK_BUILD VIVE_BUILD FATE_SAMPLES` to compare both public wire directions, every common payload family, truncated fields, partial writers, allocation failure, trace callbacks and metadata edits on actual AVC, HEVC and VVC streams.
