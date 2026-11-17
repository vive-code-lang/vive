/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Native FFmpeg object and library operations for the checked input setup. */

#include "demux_setup_accessors.h"

bool vds_grid_init_f(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    s->f = &s->d->f;
    s->ic = s->d->f.ctx;
    s->stg = s->istg->stg;
    s->tg = s->stg->params.tile_grid;
    s->autorotate = 1;
    s->apply_cropping = NULL;
    return true;
}

VIVE_DEMUX_READ(vds_grid_read_tg_nb_tiles, ViveDemuxIstgParseTileGrid, (uint64_t)(s->tg->nb_tiles))

bool vds_grid_memset(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    memset(&s->opts, 0, sizeof(s->opts));
    opt_match_per_stream_group_int(s->istg, &s->o->autorotate, s->ic, s->stg, &s->autorotate);
    return true;
}

VIVE_DEMUX_READ(vds_grid_has_autorotate, ViveDemuxIstgParseTileGrid, !!(s->autorotate))

VIVE_DEMUX_APPLY(vds_grid_set_opts_flags, ViveDemuxIstgParseTileGrid, (s->opts.flags |= OFILTER_FLAG_AUTOROTATE))

bool vds_grid_set_opts_flags_2(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    s->opts.flags |= OFILTER_FLAG_CROP;
    opt_match_per_stream_group_str(s->istg, &s->o->apply_cropping, s->ic, s->stg, &s->apply_cropping);
    return true;
}

VIVE_DEMUX_READ(vds_grid_has_apply_cropping, ViveDemuxIstgParseTileGrid, !!(s->apply_cropping))

VIVE_DEMUX_APPLY(vds_grid_strtol, ViveDemuxIstgParseTileGrid, (s->crop = strtol(s->apply_cropping, &s->p, 0)))

VIVE_DEMUX_READ(vds_grid_has_p_value, ViveDemuxIstgParseTileGrid, !!(*s->p))

VIVE_DEMUX_READ(vds_grid_has_crop, ViveDemuxIstgParseTileGrid, !!(s->crop))

VIVE_DEMUX_APPLY(vds_grid_set_opts_flags_3, ViveDemuxIstgParseTileGrid, (s->opts.flags &= ~OFILTER_FLAG_CROP))

VIVE_DEMUX_APPLY(vds_grid_bprint_init, ViveDemuxIstgParseTileGrid, (av_bprint_init(&s->bp, 0, AV_BPRINT_SIZE_UNLIMITED)))

VIVE_DEMUX_APPLY(vds_grid_init_i, ViveDemuxIstgParseTileGrid, (s->i = 0))

VIVE_DEMUX_READ(vds_grid_i_below_tg_nb_tiles, ViveDemuxIstgParseTileGrid, !!(s->i < s->tg->nb_tiles))

VIVE_DEMUX_APPLY(vds_grid_bprintf, ViveDemuxIstgParseTileGrid, (av_bprintf(&s->bp, "[%d:g:%d:%d]", s->f->index, s->stg->index, s->tg->offsets[s->i].idx)))

VIVE_DEMUX_APPLY(vds_grid_advance_i, ViveDemuxIstgParseTileGrid, (s->i++))

VIVE_DEMUX_APPLY(vds_grid_bprintf_2, ViveDemuxIstgParseTileGrid, (av_bprintf(&s->bp, "xstack=inputs=%d:layout=", s->tg->nb_tiles)))

VIVE_DEMUX_APPLY(vds_grid_init_i_2, ViveDemuxIstgParseTileGrid, (s->i_2 = 0))

VIVE_DEMUX_READ(vds_grid_i_below_tg_nb_tiles_minus_1, ViveDemuxIstgParseTileGrid, !!(s->i_2 < s->tg->nb_tiles - 1))

bool vds_grid_bprintf_3(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    av_bprintf(&s->bp, "%d_%d|", s->tg->offsets[s->i_2].horizontal,
                                      s->tg->offsets[s->i_2].vertical);
    return true;
}

VIVE_DEMUX_APPLY(vds_grid_advance_i_2, ViveDemuxIstgParseTileGrid, (s->i_2++))

bool vds_grid_bprintf_4(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    av_bprintf(&s->bp, "%d_%d:fill=0x%02X%02X%02X@0x%02X", s->tg->offsets[s->tg->nb_tiles - 1].horizontal,
                                                            s->tg->offsets[s->tg->nb_tiles - 1].vertical,
                                                            s->tg->background[0], s->tg->background[1],
                                                            s->tg->background[2], s->tg->background[3]);
    av_bprintf(&s->bp, "[%d:g:%d]", s->f->index, s->stg->index);
    s->ret = av_bprint_finalize(&s->bp, &s->graph_str);
    return true;
}

VIVE_DEMUX_READ(vds_grid_read_ret, ViveDemuxIstgParseTileGrid, (uint64_t)(s->ret))

VIVE_DEMUX_READ(vds_grid_read_tg_coded_width, ViveDemuxIstgParseTileGrid, (uint64_t)(s->tg->coded_width))

VIVE_DEMUX_READ(vds_grid_read_tg_width, ViveDemuxIstgParseTileGrid, (uint64_t)(s->tg->width))

VIVE_DEMUX_READ(vds_grid_read_tg_coded_height, ViveDemuxIstgParseTileGrid, (uint64_t)(s->tg->coded_height))

VIVE_DEMUX_READ(vds_grid_read_tg_height, ViveDemuxIstgParseTileGrid, (uint64_t)(s->tg->height))

bool vds_grid_set_opts_crop_top(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    s->opts.crop_top    = s->tg->vertical_offset;
    s->opts.crop_bottom = s->tg->coded_height - s->tg->height - s->tg->vertical_offset;
    s->opts.crop_left   = s->tg->horizontal_offset;
    s->opts.crop_right  = s->tg->coded_width - s->tg->width - s->tg->horizontal_offset;
    return true;
}

VIVE_DEMUX_APPLY(vds_grid_init_i_3, ViveDemuxIstgParseTileGrid, (s->i_3 = 0))

VIVE_DEMUX_READ(vds_grid_i_below_tg_nb_coded_side_data, ViveDemuxIstgParseTileGrid, !!(s->i_3 < s->tg->nb_coded_side_data))

bool vds_grid_packet_side_data_to_frame(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    s->sd = &s->tg->coded_side_data[s->i_3];
    s->ret = av_packet_side_data_to_frame(&s->opts.side_data, &s->opts.nb_side_data, s->sd, 0);
    return true;
}

VIVE_DEMUX_APPLY(vds_grid_advance_i_3, ViveDemuxIstgParseTileGrid, (s->i_3++))

VIVE_DEMUX_APPLY(vds_grid_fg_create, ViveDemuxIstgParseTileGrid, (s->ret = fg_create(NULL, &s->graph_str, s->d->sch, &s->opts)))

bool vds_grid_set_istg_fg(uint64_t state)
{
    ViveDemuxIstgParseTileGrid *s = (ViveDemuxIstgParseTileGrid *)(uintptr_t)state;
    s->istg->fg = filtergraphs[nb_filtergraphs-1];
    s->istg->fg->is_internal = 1;
    s->ret = 0;
    return true;
}

VIVE_DEMUX_APPLY(vds_grid_freep, ViveDemuxIstgParseTileGrid, (av_freep(&s->graph_str)))

VIVE_DEMUX_APPLY(vds_group_demux_stream_group_alloc, ViveDemuxIstgAdd, (s->dsg = demux_stream_group_alloc(s->d, s->stg)))

VIVE_DEMUX_READ(vds_group_has_dsg, ViveDemuxIstgAdd, !!(s->dsg))

VIVE_DEMUX_APPLY(vds_group_set_istg, ViveDemuxIstgAdd, (s->istg = &s->dsg->istg))

VIVE_DEMUX_READ(vds_group_read_stg_type, ViveDemuxIstgAdd, (uint64_t)(s->stg->type))

VIVE_DEMUX_APPLY(vds_group_istg_parse_tile_grid, ViveDemuxIstgAdd, (s->ret = istg_parse_tile_grid(s->o, s->d, s->istg)))

VIVE_DEMUX_READ(vds_group_read_ret, ViveDemuxIstgAdd, (uint64_t)(s->ret))

bool vds_groupalloc_allocate_array_elem(uint64_t state)
{
    ViveDemuxDemuxStreamGroupAlloc *s = (ViveDemuxDemuxStreamGroupAlloc *)(uintptr_t)state;
    s->f = &s->d->f;
    s->dsg = allocate_array_elem(&s->f->stream_groups, sizeof(*s->dsg), &s->f->nb_stream_groups);
    return true;
}

VIVE_DEMUX_READ(vds_groupalloc_has_dsg, ViveDemuxDemuxStreamGroupAlloc, !!(s->dsg))

bool vds_groupalloc_set_dsg_istg_stg(uint64_t state)
{
    ViveDemuxDemuxStreamGroupAlloc *s = (ViveDemuxDemuxStreamGroupAlloc *)(uintptr_t)state;
    s->dsg->istg.stg        = s->stg;
    s->dsg->istg.file       = s->f;
    s->dsg->istg.index      = s->stg->index;
    s->dsg->istg.class      = &input_stream_group_class;
    snprintf(s->dsg->log_name, sizeof(s->dsg->log_name), "istg#%d:%d/%s",
                 s->d->f.index, s->stg->index, avformat_stream_group_name(s->stg->type));
    return true;
}

VIVE_DEMUX_READ(vds_groupalloc_read_dsg, ViveDemuxDemuxStreamGroupAlloc, (uintptr_t)(s->dsg))
