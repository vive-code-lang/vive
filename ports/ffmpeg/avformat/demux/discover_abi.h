/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_FFMPEG_DEMUX_DISCOVER_ABI_H
#define VIVE_FFMPEG_DEMUX_DISCOVER_ABI_H
#include "clock_abi.h"
#include "intake_abi.h"
#include "open_abi.h"
#include "codecinfo_abi.h"
#include "extradata_abi.h"
#include "finish_abi.h"

bool vive_demux_discover_stream_info(uint64_t, uint64_t, uint64_t *);

bool ff_vive_dp_clock(uint64_t packet, uint64_t *index, uint64_t *pts, uint64_t *dts, uint64_t *duration);
bool ff_vive_dp_stream(uint64_t stream, uint64_t *kind, uint64_t *start, uint64_t *frames);
bool ff_vive_dp_samples(uint64_t stream, uint64_t *first, uint64_t *first_index, uint64_t *last, uint64_t *last_index);
bool ff_vive_dp_first(uint64_t stream, uint64_t stamp, uint64_t index);
bool ff_vive_dp_last(uint64_t stream, uint64_t stamp, uint64_t index);
bool ff_vive_dp_reset(uint64_t stream);
bool ff_vive_dp_span(uint64_t stream, uint64_t *measured, uint64_t *fields, uint64_t *num, uint64_t *den, uint64_t *avg_num, uint64_t *avg_den);
bool ff_vive_dp_accumulate(uint64_t stream, uint64_t measured);
bool ff_vive_dp_field_mode(uint64_t stream, uint64_t *parser, uint64_t *parsing, uint64_t *desc);
bool ff_vive_dp_repeat(uint64_t parser, uint64_t *repeat_pict);
bool ff_vive_dp_fields(uint64_t stream, uint64_t increment);
bool ff_vive_dp_log_clock(uint64_t context, uint64_t stream, uint64_t nonincreasing, uint64_t stamp);
bool ff_vive_dp_log_limit(uint64_t context, uint64_t index, uint64_t limit, uint64_t time);
bool ff_vive_ds_start(uint64_t context, uint64_t *offset, uint64_t *count, uint64_t *analyze, uint64_t *budget, uint64_t *packet);
bool ff_vive_ds_format(uint64_t context, uint64_t *format, uint64_t *flags, uint64_t *fmtflags, uint64_t *ctxflags, uint64_t *missing);
bool ff_vive_ds_skip_clear(uint64_t context, uint64_t enabled);
bool ff_vive_ds_log_before(uint64_t context);
bool ff_vive_ds_input(uint64_t stream, uint64_t *parser, uint64_t *mode, uint64_t *request, uint64_t *id, uint64_t *kind);
bool ff_vive_ds_parser(uint64_t stream, uint64_t id, uint64_t *parser);
bool ff_vive_ds_complete(uint64_t parser);
bool ff_vive_ds_codec_ts(uint64_t parser);
bool ff_vive_ds_log_parser(uint64_t context, uint64_t id);
bool ff_vive_ds_initialized(uint64_t stream, uint64_t *yes);
bool ff_vive_ds_mark(uint64_t stream);
bool ff_vive_ds_opts(uint64_t job, uint64_t index, uint64_t *opts);
bool ff_vive_ds_scope(uint64_t job, uint64_t opts, uint64_t *handle);
bool ff_vive_ds_has_codec(uint64_t stream, uint64_t *codec);
bool ff_vive_ds_log_open(uint64_t context);
bool ff_vive_ds_limits(uint64_t context, uint64_t *fps, uint64_t *max_ts);
bool ff_vive_ds_unreliable(uint64_t context, uint64_t stream, uint64_t *yes);
bool ff_vive_ds_rates(uint64_t stream, uint64_t *rate, uint64_t *avg, uint64_t *count, uint64_t *fields, uint64_t *frames, uint64_t *disposition);
bool ff_vive_ds_delay_state(uint64_t stream, uint64_t *evidence, uint64_t *bframes, uint64_t *first, uint64_t *extra);
bool ff_vive_ds_interrupt(uint64_t context, uint64_t *yes);
bool ff_vive_ds_log_interrupt(uint64_t context);
bool ff_vive_ds_log_complete(uint64_t context);
bool ff_vive_ds_log_budget(uint64_t context, uint64_t budget);
bool ff_vive_ds_log_rate(uint64_t context, uint64_t index);
bool ff_vive_ds_read(uint64_t context, uint64_t packet, uint64_t *status);
bool ff_vive_ds_queue(uint64_t context, uint64_t packet, uint64_t *status, uint64_t *tail);
bool ff_vive_ds_add_rate(uint64_t context, uint64_t stream, uint64_t dts);
bool ff_vive_ds_delay_evidence(uint64_t stream);
bool ff_vive_ds_internal(uint64_t context, uint64_t *internal);
bool ff_vive_ds_inc(uint64_t stream);
bool ff_vive_ds_private_whitelist(uint64_t scope, uint64_t whitelist);
bool ff_vive_ds_free_private(uint64_t scope);
bool ff_vive_ds_queued(uint64_t context, uint64_t *packets);
bool ff_vive_ds_reorder(uint64_t context, uint64_t index, uint64_t head);
bool ff_vive_ds_log_decode(uint64_t context, uint64_t index);
bool ff_vive_ds_calculate(uint64_t context);
bool ff_vive_ds_finish(uint64_t context, uint64_t offset, uint64_t budget, uint64_t ret, uint64_t *status);
bool ff_vive_ds_cleanup(uint64_t context, uint64_t ret, uint64_t count, uint64_t *status);
bool ff_vive_ds_errors(uint64_t *interrupted, uint64_t *again);
#endif
