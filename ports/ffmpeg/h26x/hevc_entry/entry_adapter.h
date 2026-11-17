/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_hevc_entry.h>

typedef struct FFViveSliceJob {
    HEVCContext *s;
    const HEVCLayerContext *l;
    const H2645NAL *nal;
    GetBitContext *gb;
    int *results;
} FFViveSliceJob;

static inline FFViveSliceJob *entry_job(uint64_t word)
{
    return (FFViveSliceJob *)(uintptr_t)word;
}

bool ff_vive_hwpp_shape(uint64_t job, uint64_t *slice, uint64_t *entries, uint64_t *width,
                        uint64_t *height, uint64_t *workers, uint64_t *locals)
{
    const HEVCContext *s = entry_job(job)->s;
    *slice = s->sh.slice_ctb_addr_rs;
    *entries = s->sh.num_entry_point_offsets;
    *width = s->pps->sps->ctb_width;
    *height = s->pps->sps->ctb_height;
    *workers = s->avctx->thread_count;
    *locals = s->nb_local_ctx;
    return true;
}

bool ff_vive_hwpp_error(uint64_t job, uint64_t reason, uint64_t *status)
{
    const HEVCContext *s = entry_job(job)->s;
    if (reason == 0)
        av_log(s->avctx, AV_LOG_ERROR, "WPP ctb addresses are wrong (%d %d %d %d)\n",
               s->sh.slice_ctb_addr_rs, s->sh.num_entry_point_offsets,
               s->pps->sps->ctb_width, s->pps->sps->ctb_height);
    else if (reason == 1)
        av_log(s->avctx, AV_LOG_ERROR, "entry_point_offset table is corrupted\n");
    *status = (uint32_t)(reason == 2 ? AVERROR(ENOMEM) : AVERROR_INVALIDDATA);
    return true;
}

bool ff_vive_hwpp_grow_locals(uint64_t job, uint64_t workers, uint64_t *ok)
{
    HEVCContext *s = entry_job(job)->s;
    HEVCLocalContext *array = av_malloc_array(workers, sizeof(*array));
    if (array) {
        memcpy(array, s->local_ctx, s->nb_local_ctx * sizeof(*array));
        av_free(s->local_ctx);
        s->local_ctx = array;
    }
    *ok = array != NULL;
    return true;
}

bool ff_vive_hwpp_init_local(uint64_t job, uint64_t i)
{
    HEVCContext *s = entry_job(job)->s;
    HEVCLocalContext *worker = &s->local_ctx[i];
    memset(worker, 0, sizeof(*worker));
    worker->logctx = s->avctx;
    worker->parent = s;
    worker->common_cabac_state = &s->cabac;
    return true;
}

bool ff_vive_hwpp_local_count(uint64_t job, uint64_t n)
{
    entry_job(job)->s->nb_local_ctx = n;
    return true;
}

bool ff_vive_hwpp_offsets(uint64_t job, uint64_t *ok)
{
    FFViveSliceJob *j = entry_job(job);
    const SliceHeader *sh = &j->s->sh;
    size_t count = sh->num_entry_point_offsets;
    *ok = vive_hevc_entry_offsets((const uint8_t *)sh->entry_point_offset, count * sizeof(unsigned),
                                  (const uint8_t *)j->nal->skipped_bytes_pos, j->nal->skipped_bytes * sizeof(int),
                                  (uint8_t *)sh->offset, (count + 1) * sizeof(int),
                                  (uint8_t *)sh->size, (count + 1) * sizeof(int),
                                  sh->data_offset, j->nal->size, HAVE_BIGENDIAN);
    return true;
}

bool ff_vive_hwpp_set_data(uint64_t job)
{
    FFViveSliceJob *j = entry_job(job);
    j->s->data = j->nal->data;
    return true;
}

bool ff_vive_hwpp_reset_worker(uint64_t job, uint64_t i)
{
    HEVCContext *s = entry_job(job)->s;
    s->local_ctx[i].first_qp_group = 1;
    s->local_ctx[i].qp_y = s->local_ctx[0].qp_y;
    return true;
}

bool ff_vive_hwpp_clear_error(uint64_t job)
{
    atomic_store(&entry_job(job)->s->wpp_err, 0);
    return true;
}

bool ff_vive_hwpp_progress_count(uint64_t job, uint64_t *count)
{
    *count = entry_job(job)->s->nb_wpp_progress;
    return true;
}

bool ff_vive_hwpp_grow_progress(uint64_t job, uint64_t count, uint64_t *ok)
{
    HEVCContext *s = entry_job(job)->s;
    void *p = av_realloc_array(s->wpp_progress, count, sizeof(*s->wpp_progress));
    if (p) {
        s->wpp_progress = p;
        memset(s->wpp_progress + s->nb_wpp_progress, 0,
               (count - s->nb_wpp_progress) * sizeof(*s->wpp_progress));
    }
    *ok = p != NULL;
    return true;
}

bool ff_vive_hwpp_init_progress(uint64_t job, uint64_t i, uint64_t *result)
{
    *result = (uint32_t)ff_thread_progress_init(&entry_job(job)->s->wpp_progress[i], 1);
    return true;
}

bool ff_vive_hwpp_store_progress_count(uint64_t job, uint64_t n)
{
    entry_job(job)->s->nb_wpp_progress = n;
    return true;
}

bool ff_vive_hwpp_reset_progress(uint64_t job, uint64_t i)
{
    ff_thread_progress_reset(&entry_job(job)->s->wpp_progress[i]);
    return true;
}

bool ff_vive_hwpp_results(uint64_t job, uint64_t count, uint64_t *ok)
{
    FFViveSliceJob *j = entry_job(job);
    j->results = av_calloc(count, sizeof(*j->results));
    *ok = j->results != NULL;
    return true;
}

bool ff_vive_hwpp_execute_rows(uint64_t job, uint64_t count)
{
    FFViveSliceJob *j = entry_job(job);
    j->s->avctx->execute2(j->s->avctx, hls_decode_entry_wpp, j->s->local_ctx, j->results, count);
    return true;
}

bool ff_vive_hwpp_row_result(uint64_t job, uint64_t i, uint64_t *value)
{
    *value = (uint32_t)entry_job(job)->results[i];
    return true;
}

bool ff_vive_hwpp_release_results(uint64_t job)
{
    av_free(entry_job(job)->results);
    return true;
}

bool ff_vive_hentry_flags(uint64_t job, uint64_t *first, uint64_t *dependent, uint64_t *type,
                          uint64_t *hardware, uint64_t *scc)
{
    const HEVCContext *s = entry_job(job)->s;
    *first = s->sh.first_slice_in_pic_flag;
    *dependent = s->sh.dependent_slice_segment_flag;
    *type = s->sh.slice_type;
    *hardware = s->avctx->hwaccel != NULL;
    *scc = s->avctx->profile == AV_PROFILE_HEVC_SCC;
    return true;
}

bool ff_vive_hentry_increment(uint64_t job)
{
    entry_job(job)->s->slice_idx++;
    return true;
}

bool ff_vive_hentry_lists(uint64_t job, uint64_t *status)
{
    *status = (uint32_t)ff_hevc_slice_rpl(entry_job(job)->s);
    return true;
}

bool ff_vive_hentry_list_error(uint64_t job)
{
    av_log(entry_job(job)->s->avctx, AV_LOG_WARNING, "Error constructing the reference lists for the current slice.\n");
    return true;
}

bool ff_vive_hentry_initialized(uint64_t job)
{
    entry_job(job)->s->slice_initialized = 1;
    return true;
}

bool ff_vive_hentry_hardware(uint64_t job, uint64_t *status)
{
    FFViveSliceJob *j = entry_job(job);
    *status = (uint32_t)FF_HW_CALL(j->s->avctx, decode_slice, j->nal->raw_data, j->nal->raw_size);
    return true;
}

bool ff_vive_hentry_previous(uint64_t job, uint64_t *previous, uint64_t *current)
{
    FFViveSliceJob *j = entry_job(job);
    const HEVCPPS *pps = j->s->pps;
    int tile = pps->ctb_addr_rs_to_ts[j->s->sh.slice_ctb_addr_rs];
    *previous = (uint32_t)j->l->tab_slice_address[pps->ctb_addr_ts_to_rs[tile - 1]];
    *current = (uint32_t)j->s->sh.slice_addr;
    return true;
}

bool ff_vive_hentry_error(uint64_t job, uint64_t reason, uint64_t *status)
{
    AVCodecContext *avctx = entry_job(job)->s->avctx;
    if (reason == 0)
        av_log(avctx, AV_LOG_ERROR, "SCC profile is not yet implemented in hevc native decoder.\n");
    else
        av_log(avctx, AV_LOG_ERROR, "Previous slice segment missing\n");
    *status = (uint32_t)(reason == 0 ? AVERROR_PATCHWELCOME : AVERROR_INVALIDDATA);
    return true;
}

bool ff_vive_hentry_quantization(uint64_t job, uint64_t *delta, uint64_t *qp)
{
    const HEVCContext *s = entry_job(job)->s;
    *delta = s->pps->cu_qp_delta_enabled_flag;
    *qp = (uint32_t)s->sh.slice_qp;
    return true;
}

bool ff_vive_hentry_first_group(uint64_t job, uint64_t first)
{
    entry_job(job)->s->local_ctx[0].first_qp_group = first;
    return true;
}

bool ff_vive_hentry_set_qp(uint64_t job, uint64_t qp)
{
    entry_job(job)->s->local_ctx[0].qp_y = (int32_t)qp;
    return true;
}

bool ff_vive_hentry_clear_offsets(uint64_t job)
{
    HEVCLocalContext *lc = &entry_job(job)->s->local_ctx[0];
    lc->tu.cu_qp_offset_cb = 0;
    lc->tu.cu_qp_offset_cr = 0;
    return true;
}

bool ff_vive_hentry_mode(uint64_t job, uint64_t *threaded, uint64_t *entries,
                         uint64_t *rows, uint64_t *cols, uint64_t *sync)
{
    const HEVCContext *s = entry_job(job)->s;
    *threaded = s->avctx->active_thread_type == FF_THREAD_SLICE;
    *entries = s->sh.num_entry_point_offsets;
    *rows = s->pps->num_tile_rows;
    *cols = s->pps->num_tile_columns;
    *sync = s->pps->entropy_coding_sync_enabled_flag;
    return true;
}

bool ff_vive_hentry_serial(uint64_t job, uint64_t *status)
{
    FFViveSliceJob *j = entry_job(job);
    *status = (uint32_t)hls_decode_entry(j->s, j->gb);
    return true;
}

static int decode_slice_data(HEVCContext *s, const HEVCLayerContext *l,
                             const H2645NAL *nal, GetBitContext *gb)
{
    FFViveSliceJob job = { s, l, nal, gb, NULL };
    uint64_t status;
    return vive_hevc_run_slice_segments((uintptr_t)&job, &status) ? (int32_t)status : AVERROR_INVALIDDATA;
}
