# Assigning text to AVOptions

`fields.vive` resolves public `av_opt_set` calls and routes a complete field to either the array parser or its scalar value parser. Already-resolved dictionary and option-string callers enter the same dispatch. It
implements null handling, boolean spellings, numeric format fallback,
duration range checks, and which errors FFmpeg reports. Media parsing uses
the original libavutil APIs for image size, rate, color, duration and channel
layout. Numeric expressions, binary, strings and dictionaries call their
respective option providers.

A layout option can receive a string that points into its own custom channel
map. Surface keeps the old layout alive until the new layout has been parsed
and any diagnostic has consumed that string. It releases a disjoint old map
before parsing.

The public fixture compares `av_opt_set` results, field contents, rendered errors and the format strings passed to log callbacks
against the pristine build on the same host. Its `borrowed` mode reads from a
live custom map. Compare that output to pristine `detached` mode, which runs
the same assignments with independent storage.
