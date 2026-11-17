/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "motion_api.h"

typedef struct VERMotion {
    ERContext *s;
    ptrdiff_t step, stride;
} VERMotion;

static VERMotion *verm_job(uint64_t h) { return (VERMotion *)(uintptr_t)h; }

bool verm_grid(uint64_t h, uint64_t *w, uint64_t *height, uint64_t *stride,
               uint64_t *step, uint64_t *motion_stride, uint64_t *big)
{
    VERMotion *j = verm_job(h);
    *w = j->s->mb_width;
    *height = j->s->mb_height;
    *stride = j->s->mb_stride;
    *step = j->step;
    *motion_stride = j->stride;
    *big = HAVE_BIGENDIAN;
    return true;
}

bool verm_previous(uint64_t h, uint64_t *present, uint64_t *height,
                   uint64_t *vectors, uint64_t *tf)
{
    const ERPicture *p = &verm_job(h)->s->last_pic;
    *present = p->f && p->f->data[0];
    *height = p->f ? p->f->height : 0;
    *vectors = p->motion_val[0] != NULL;
    *tf = p->tf != NULL;
    return true;
}

bool verm_next(uint64_t h, uint64_t *present, uint64_t *height)
{
    const AVFrame *f = verm_job(h)->s->next_pic.f;
    *present = f && f->data[0];
    *height = f ? f->height : 0;
    return true;
}

bool verm_strategy(uint64_t h, uint64_t *guess, uint64_t *favor, uint64_t *intra,
                   uint64_t *h264, uint64_t *blocks)
{
    const ERContext *s = verm_job(h)->s;
    *guess = !!(s->avctx->error_concealment & FF_EC_GUESS_MVS);
    *favor = !!(s->avctx->error_concealment & FF_EC_FAVOR_INTER);
    *intra = s->cur_pic.f && s->cur_pic.f->pict_type == AV_PICTURE_TYPE_I;
    *h264 = s->avctx->codec_id == AV_CODEC_ID_H264;
    *blocks = s->mb_num;
    return true;
}

bool verm_wait_frame(uint64_t h, uint64_t row)
{
    ff_thread_await_progress(verm_job(h)->s->last_pic.tf, (int32_t)row, 0);
    return true;
}

bool verm_wait_progress(uint64_t h, uint64_t row)
{
    ff_thread_progress_await(verm_job(h)->s->last_pic.progress, (int32_t)row);
    return true;
}

bool verm_index(uint64_t h, uint64_t index, uint64_t *xy)
{
    *xy = verm_job(h)->s->mb_index2xy[index];
    return true;
}

bool verm_errors(uint64_t h, uint64_t xy, uint64_t *out)
{
    *out = verm_job(h)->s->error_status_table[xy];
    return true;
}

bool verm_type(uint64_t h, uint64_t xy, uint64_t *out)
{
    *out = verm_job(h)->s->cur_pic.mb_type[xy];
    return true;
}

bool verm_reference_vector(uint64_t h, uint64_t last, uint64_t motion,
                           uint64_t xy, uint64_t *packed)
{
    ERContext *s = verm_job(h)->s;
    const ERPicture *p = last ? &s->last_pic : &s->cur_pic;
    const int16_t *v = p->motion_val[0][motion];
    *packed = (uint16_t)v[0] | (uint64_t)(uint16_t)v[1] << 16 |
              (uint64_t)(uint8_t)p->ref_index[0][4 * xy] << 32;
    return true;
}

bool verm_store_vector(uint64_t h, uint64_t motion, uint64_t packed)
{
    int16_t *v = verm_job(h)->s->cur_pic.motion_val[0][motion];
    v[0] = (int16_t)packed;
    v[1] = (int16_t)(packed >> 16);
    return true;
}

bool verm_store_ref(uint64_t h, uint64_t xy, uint64_t packed)
{
    verm_job(h)->s->cur_pic.ref_index[0][4 * xy] = (int8_t)(packed >> 32);
    return true;
}

bool verm_current_vector(uint64_t h, uint64_t packed)
{
    int *v = verm_job(h)->s->mv[0][0];
    v[0] = (int16_t)packed;
    v[1] = (int16_t)(packed >> 16);
    return true;
}

bool verm_result_vector(uint64_t h, uint64_t *x, uint64_t *y)
{
    const int *v = verm_job(h)->s->mv[0][0];
    *x = (uint64_t)(int64_t)v[0];
    *y = (uint64_t)(int64_t)v[1];
    return true;
}

bool verm_decode(uint64_t h, uint64_t packed, uint64_t direction, uint64_t x, uint64_t y)
{
    ERContext *s = verm_job(h)->s;
    s->decode_mb(s->opaque, (int8_t)(packed >> 32), direction, MV_TYPE_16X16, &s->mv, x, y, 0, 0);
    return true;
}

bool verm_decode_score(uint64_t h, uint64_t packed, uint64_t x, uint64_t y,
                       uint64_t edges, uint64_t *score)
{
    AVFrame *frame = verm_job(h)->s->cur_pic.f;
    const uint8_t *block = frame->data[0] + (ptrdiff_t)x * 16 + (ptrdiff_t)y * 16 * frame->linesize[0];
    verm_decode(h, packed, MV_DIR_FORWARD, x, y);

    /* Borrow the reconstructed pixels after the decoder has written them. */
    ptrdiff_t pitch = frame->linesize[0];
    ptrdiff_t top = edges & 4 ? -pitch : 0;
    ptrdiff_t bottom = (15 + !!(edges & 8)) * pitch;
    ptrdiff_t first = FFMIN(top, bottom) - !!(edges & 1);
    ptrdiff_t end = FFMAX(top, bottom) + 16 + !!(edges & 2);
    return vive_er_motion_score(block + first, end - first, -first, (uint64_t)pitch, edges, score);
}

bool verm_sad(uint64_t h, uint64_t x, uint64_t y, uint64_t below, uint64_t *score)
{
    ERContext *s = verm_job(h)->s;
    ptrdiff_t pitch = s->cur_pic.f->linesize[0];
    ptrdiff_t offset = ((ptrdiff_t)x + (ptrdiff_t)y * pitch) * 16;
    const uint8_t *last = s->last_pic.f->data[0] + offset;
    const uint8_t *other = below ? last + 16 * pitch : s->cur_pic.f->data[0] + offset;
    *score = s->sad(NULL, last, other, pitch, 16);
    return true;
}

static void guess_mv(ERContext *s)
{
    VERMotion job = { .s = s };
    uint8_t candidates[8 * sizeof(uint64_t)];
    set_mv_strides(s, &job.step, &job.stride);
    size_t scratch = (size_t)s->mb_stride * s->mb_height * (4 * sizeof(int) + 1);
    vive_er_motion_guess((uintptr_t)&job, s->er_temp_buffer, scratch, candidates, sizeof(candidates));
}

static int is_intra_more_likely(ERContext *s)
{
    VERMotion job = { .s = s };
    uint64_t likely;
    vive_er_motion_intra((uintptr_t)&job, &likely);
    return likely;
}
