/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DEMUX_FINISH_ABI_H
#define VIVE_DEMUX_FINISH_ABI_H
#include "open_abi.h"

bool vive_demux_finish_finish(uint64_t context, uint64_t offset, uint64_t probesize, uint64_t ret, uint64_t *status);
bool vive_demux_finish_cleanup(uint64_t context, uint64_t ret, uint64_t count, uint64_t *status);

bool ff_vive_df_codec(uint64_t stream, uint64_t *kind, uint64_t *raw, uint64_t *tag, uint64_t *bits, uint64_t *service);
bool ff_vive_df_raw_tag(uint64_t stream, uint64_t *tag, uint64_t *matches);
bool ff_vive_df_set_tag(uint64_t stream, uint64_t tag);
bool ff_vive_df_duration(uint64_t stream, uint64_t *fields, uint64_t *duration, uint64_t *avg, uint64_t *num, uint64_t *den);
bool ff_vive_df_set_average(uint64_t stream, uint64_t num, uint64_t den);
bool ff_vive_df_standard_fps(uint64_t index, uint64_t *fps);
bool ff_vive_df_standard_rates(uint64_t context, uint64_t stream, uint64_t *prefer, uint64_t *cn, uint64_t *cd);
bool ff_vive_df_video(uint64_t stream, uint64_t *rate, uint64_t *fields, uint64_t *cn, uint64_t *cd, uint64_t *dar_num, uint64_t *dar_den, uint64_t *height, uint64_t *width);
bool ff_vive_df_set_rate(uint64_t stream, uint64_t num, uint64_t den);
bool ff_vive_df_set_aspect(uint64_t stream, uint64_t num, uint64_t den);
bool ff_vive_df_codec_rate(uint64_t stream);
bool ff_vive_df_audio_bits(uint64_t stream);
bool ff_vive_df_disposition(uint64_t stream, uint64_t value);
bool ff_vive_df_timings(uint64_t context, uint64_t offset);
bool ff_vive_df_clear_skip(uint64_t context);
bool ff_vive_df_parameters_state(uint64_t stream, uint64_t *initialized, uint64_t *kind, uint64_t *fmt);
bool ff_vive_df_sample_format(uint64_t stream);
bool ff_vive_df_check_parameters(uint64_t stream, uint64_t *complete, uint64_t *message);
bool ff_vive_df_warning(uint64_t context, uint64_t index, uint64_t stream, uint64_t message);
bool ff_vive_df_chapters(uint64_t context, uint64_t *status);
bool ff_vive_df_from_context(uint64_t context, uint64_t stream, uint64_t *status);
bool ff_vive_df_rc_fields(uint64_t stream, uint64_t *size, uint64_t *minrate, uint64_t *maxrate);
bool ff_vive_df_cpb_new(uint64_t *props, uint64_t *size);
bool ff_vive_df_cpb_buffer(uint64_t props, uint64_t size);
bool ff_vive_df_cpb_min(uint64_t props, uint64_t value);
bool ff_vive_df_cpb_max(uint64_t props, uint64_t value);
bool ff_vive_df_cpb_add(uint64_t stream, uint64_t props, uint64_t size, uint64_t *added);
bool ff_vive_df_cpb_free(uint64_t props);
bool ff_vive_df_uninit(uint64_t stream);
bool ff_vive_df_group_count(uint64_t context, uint64_t *count);
bool ff_vive_df_lcevc(uint64_t context, uint64_t index, uint64_t *group);
bool ff_vive_df_dimensions(uint64_t group, uint64_t *width, uint64_t *height);
bool ff_vive_df_set_dimensions(uint64_t group);
bool ff_vive_df_info(uint64_t stream, uint64_t *info);
bool ff_vive_df_release_info(uint64_t stream);
bool ff_vive_df_release_bsf(uint64_t stream);
bool ff_vive_df_has_io(uint64_t context, uint64_t *io);
bool ff_vive_df_report_io(uint64_t context, uint64_t count);
#endif
