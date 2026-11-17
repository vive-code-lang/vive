# Numeric option expressions

This provider implements FFmpeg 8.1.1's `set_string_number`. The seven public
`av_opt_eval_*` functions share it with the numeric path of `av_opt_set`.

Surface selects named constants from the correct option unit, follows child
lookup flags, fills the AVExpr name/value table and applies each accepted
flags term immediately. If the next term fails, earlier writes remain visible.
Each step borrows the live input again because the previous write may have
changed overlapping storage. The numeric writer and AVExpr evaluator use their
original FFmpeg entry points, so their Surface providers compose independently.

The rational shortcut accepts two signed decimal integers separated by a colon
or slash and consumes the entire input. It scans ordinary fields in Surface.
Wide decimal fields and locale-specific leading bytes use the host's single
integer conversion. Darwin and glibc differ on the number of digits
`sscanf` consumes. This matters for a long zero-padded numerator and separator.

`public.c` exercises the evaluator and setter APIs, including child and unit
lookup, table capacity, deprecation and error logs, overlapping flag input and
output, partial writes and libc's rational field width. From the project root,
build it against each configured FFmpeg tree and compare its stdout to the
pristine tree's stdout on the same host. Link the candidate's
`libvive_opt_expression.a` after its `libavutil.a`. The upstream
`make fate-opt` also exercises this path.
