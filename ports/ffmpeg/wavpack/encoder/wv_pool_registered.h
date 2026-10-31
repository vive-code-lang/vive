/* SPDX-License-Identifier: LGPL-2.1-or-later */
typedef struct WvPoolJob {
    WavPackEncodeContext *s;
    WvPlaneSlot slot;
} WvPoolJob;

enum WvPoolField {
    WV_POOL_TERM, WV_POOL_BEST, WV_POOL_TEMP, WV_POOL_INPUT, WV_POOL_JOINT, WV_POOL_ORIGINAL
};

bool ff_vive_wv_pool_slot(uint64_t handle, uint64_t field, uint64_t row,
                          uint64_t channel, uint64_t *address)
{
    WvPoolJob *job = (void *)(uintptr_t)handle;
    WavPackEncodeContext *s = job->s;
    switch (field) {
    case WV_POOL_TERM:
        job->slot = (WvPlaneSlot){&s->sampleptrs[row][channel], &s->sampleptrs_size[row][channel]};
        break;
    case WV_POOL_BEST:
        job->slot = (WvPlaneSlot){&s->best_buffer[channel], &s->best_buffer_size[channel]};
        break;
    case WV_POOL_TEMP:
        job->slot = (WvPlaneSlot){&s->temp_buffer[row][channel], &s->temp_buffer_size[row][channel]};
        break;
    case WV_POOL_INPUT:
        job->slot = (WvPlaneSlot){&s->samples[channel], &s->samples_size[channel]};
        break;
    case WV_POOL_JOINT:
        job->slot = channel ? (WvPlaneSlot){&s->js_right, &s->js_right_size} :
                              (WvPlaneSlot){&s->js_left, &s->js_left_size};
        break;
    case WV_POOL_ORIGINAL:
        job->slot = channel ? (WvPlaneSlot){&s->orig_r, &s->orig_r_size} :
                              (WvPlaneSlot){&s->orig_l, &s->orig_l_size};
        break;
    default:
        return false;
    }
    *address = (uintptr_t)&job->slot;
    return true;
}

bool ff_vive_wv_slot_take(uint64_t handle, uint64_t *address, uint64_t *capacity)
{
    WvPlaneSlot *slot = (void *)(uintptr_t)handle;
    *address = (uintptr_t)*slot->data;
    *capacity = *slot->size;
    *slot->data = NULL;
    *slot->size = 0;
    return true;
}

static int allocate_buffers2(WavPackEncodeContext *s, int terms)
{
    WvPoolJob job = {.s = s};
    uint64_t status;
    return vive_wv_term_planes((uintptr_t)&job, terms, s->flags, s->block_samples,
                               AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static int allocate_buffers(WavPackEncodeContext *s)
{
    WvPoolJob job = {.s = s};
    uint64_t status;
    return vive_wv_search_planes((uintptr_t)&job, s->flags, s->block_samples,
                                 AVERROR(EINVAL), AVERROR(ENOMEM), &status)
           ? (int)(int64_t)status : AVERROR_EXTERNAL;
}

static av_cold int wavpack_encode_close(AVCodecContext *ctx)
{
    WvPoolJob job = {.s = ctx->priv_data};
    return vive_wv_close_work_planes((uintptr_t)&job) ? 0 : AVERROR_EXTERNAL;
}
