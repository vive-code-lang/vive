/* SPDX-License-Identifier: LGPL-2.1-or-later */
#ifndef VIVE_DOVI_COLOR_ADAPTER_H
#define VIVE_DOVI_COLOR_ADAPTER_H
#define DVC(name, ...) DV_SERVICE(ff_vive_dvcolor_##name, __VA_ARGS__)

DVC(storage, uint64_t job, uint64_t *color)
{
    *color = (uintptr_t)dvr(job)->ctx->dm;
    return true;
}

DVC(alloc, uint64_t job, uint64_t *color)
{
    DOVIContext *s = dvr(job)->ctx;
    s->dm = av_refstruct_allocz(sizeof(*s->dm));
    *color = (uintptr_t)s->dm;
    return true;
}

DVC(activate, uint64_t job, uint64_t id, uint64_t refresh)
{
    DOVIContext *s = dvr(job)->ctx;
    s->color = s->dm;
    s->dm->dm_metadata_id = id;
    s->dm->scene_refresh_flag = refresh;
    return true;
}

DVC(default, uint64_t job)
{
    DOVIContext *s = dvr(job)->ctx;
    s->color = &ff_dovi_color_default;
    av_refstruct_unref(&s->ext_blocks);
    return true;
}

DVC(rational, uint64_t color, uint64_t matrix, uint64_t i, uint64_t num, uint64_t den)
{
    AVDOVIColorMetadata *dm = (AVDOVIColorMetadata *)(uintptr_t)color;
    AVRational *const vectors[] = {dm->ycc_to_rgb_matrix, dm->ycc_to_rgb_offset, dm->rgb_to_lms_matrix};
    vectors[matrix][i] = av_make_q((int)(int32_t)num, den);
    return true;
}

DVC(transfer, uint64_t color, uint64_t eotf, uint64_t p0, uint64_t p1, uint64_t p2, uint64_t depth)
{
    AVDOVIColorMetadata *dm = (AVDOVIColorMetadata *)(uintptr_t)color;
    dm->signal_eotf = eotf;
    dm->signal_eotf_param0 = p0;
    dm->signal_eotf_param1 = p1;
    dm->signal_eotf_param2 = p2;
    dm->signal_bit_depth = depth;
    return true;
}

DVC(signal, uint64_t color, uint64_t space, uint64_t chroma, uint64_t full,
    uint64_t low, uint64_t high, uint64_t diagonal)
{
    AVDOVIColorMetadata *dm = (AVDOVIColorMetadata *)(uintptr_t)color;
    dm->signal_color_space = space;
    dm->signal_chroma_format = chroma;
    dm->signal_full_range_flag = full;
    dm->source_min_pq = low;
    dm->source_max_pq = high;
    dm->source_diagonal = diagonal;
    return true;
}

DVC(ext, uint64_t job, uint64_t *ext)
{
    *ext = (uintptr_t)dvr(job)->ctx->ext_blocks;
    return true;
}

DVC(clear_count, uint64_t ext, uint64_t dynamic)
{
    DOVIExt *p = (DOVIExt *)(uintptr_t)ext;
    int *const counts[] = {&p->num_static, &p->num_dynamic};
    *counts[dynamic] = 0;
    return true;
}

DVC(extensions, uint64_t job, uint64_t pos, uint64_t version, uint64_t compression,
    uint64_t errors, uint64_t *status, uint64_t *next)
{
    DoviPacket *packet = dvr(job);
    ff_vive_h26x_at(&packet->bits, pos);
    *status = (uint32_t)parse_ext_blocks(packet->ctx, &packet->bits, version, compression, errors);
    *next = get_bits_count(&packet->bits);
    return true;
}

DVC(ids, uint64_t job, uint64_t affected, uint64_t current)
{
    avpriv_request_sample(dvr(job)->ctx->logctx, "affected/current_dm_metadata_id mismatch? %u != %u\n",
                          (unsigned)affected, (unsigned)current);
    return true;
}

DVC(invalid, uint64_t job, uint64_t field, uint64_t value)
{
    static const char *const forms[] = {
        "RPU validation failed: 0 <= affected_dm_id = %d <= DOVI_MAX_DM_ID\n",
        "RPU validation failed: 0 <= current_dm_id = %d <= DOVI_MAX_DM_ID\n",
        "RPU validation failed: 8 <= color->signal_bit_depth = %d <= 16\n",
    };
    av_log(dvr(job)->ctx->logctx, AV_LOG_ERROR, forms[field], (int)value);
    return true;
}
#undef DVC
#undef DV_SERVICE
#endif
