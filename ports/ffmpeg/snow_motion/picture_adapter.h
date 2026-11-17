/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "snow_picture.h"
#include "picture_api.h"

bool vsdp_node(uint64_t ctx, uint64_t at, uint64_t *motion, uint64_t *attr)
{
    const BlockNode *b = &((SnowContext *)(uintptr_t)ctx)->block[at];
    *motion = (uint16_t)b->mx | (uint64_t)(uint16_t)b->my << 16 | (uint64_t)b->ref << 32;
    *attr = b->color[0] | (unsigned)b->color[1] << 8 | (unsigned)b->color[2] << 16 |
            (uint64_t)b->type << 24 | (uint64_t)b->level << 32;
    return true;
}

typedef struct SnowSlicePrediction {
    SnowContext *s;
    slice_buffer *slices;
    IDWTELEM *plane_residual;
    int plane;
    uint8_t *pixels;
    const uint8_t *weights;
    int width, height, pitch, residual_pitch, absolute;
} SnowSlicePrediction;

bool vsdp_key_row(uint64_t job, uint64_t y, uint64_t w, uint64_t add)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    IDWTELEM *line = p->slices ? p->slices->line[y] : p->plane_residual + (ptrdiff_t)y*p->residual_pitch;
    uint8_t *pixels = add ? p->pixels + (ptrdiff_t)y*p->pitch : NULL;
    return vive_snow_key_line((uint8_t *)line, sizeof(*line)*w, pixels, add ? w : 0,
                             w, add, HAVE_BIGENDIAN);
}

bool vsdp_predict(uint64_t job, uint64_t at, uint64_t slot, uint64_t step,
                  uint64_t x, uint64_t y, uint64_t w, uint64_t h)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    SnowContext *s = p->s;
    uint8_t *scratch = s->scratchbuf;
    ff_snow_pred_block(s, scratch + (3 + (ptrdiff_t)slot)*(ptrdiff_t)step, scratch,
                       p->pitch, x, y, w, h, &s->block[at],
                       p->plane, p->width, p->height);
    return true;
}

bool vsdp_blend(uint64_t job, uint64_t slots, uint64_t step, uint64_t mask,
                uint64_t ox, uint64_t oy, uint64_t pitch, uint64_t x, uint64_t y,
                uint64_t w, uint64_t h, uint64_t add)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    SnowContext *s = p->s;
    const int stride = p->pitch;
    uint8_t *blocks[4];
    for (int i = 0; i < 4; i++)
        blocks[i] = s->scratchbuf + (3 + (ptrdiff_t)(slots >> (2*i) & 3))*(ptrdiff_t)step;
    const uint8_t *weights = (p->weights ? p->weights : ff_obmc_tab[mask]) + ox + oy*pitch;
    uint8_t *dst = add || p->slices ? p->pixels + x + (ptrdiff_t)y*stride : NULL;
    if (p->slices) {
        s->dwt.inner_add_yblock(weights, pitch, blocks, w, h, x, y, stride, p->slices, add, dst);
    } else {
        /* View the clipped region of a flat picture or custom encoder residual plane. */
        IDWTELEM *lines[MB_SIZE];
        slice_buffer view = { .line = lines };
        ptrdiff_t ix = p->absolute ? x : ox, iy = p->absolute ? y : oy;
        for (int row = 0; row < h; row++)
            lines[row] = p->plane_residual + ix + (iy + row)*p->residual_pitch;
        ff_snow_inner_add_yblock(weights, pitch, blocks, w, h, 0, 0, stride, &view, add, dst);
    }
    return true;
}

bool vsdp_export(uint64_t job, uint64_t w, uint64_t h, uint64_t x, uint64_t y,
                 uint64_t mx, uint64_t my, uint64_t sx, uint64_t sy, uint64_t source)
{
    SnowSlicePrediction *p = (SnowSlicePrediction *)(uintptr_t)job;
    AVMotionVector *m = &p->s->avmv[p->s->avmv_index++];
    m->w = w; m->h = h; m->dst_x = x; m->dst_y = y;
    m->motion_x = mx; m->motion_y = my; m->motion_scale = 8;
    m->src_x = sx; m->src_y = sy; m->source = source; m->flags = 0;
    return true;
}


static void snow_predict_rows(SnowContext *s, slice_buffer *slices, IDWTELEM *buffer,
                              int plane, int add, unsigned first, unsigned end)
{
    const Plane *p = &s->plane[plane];
    SnowSlicePrediction job = {s,slices,buffer,plane,s->current_picture->data[plane],NULL,
                               p->width,p->height,s->current_picture->linesize[plane],p->width,1};
    vive_snow_predict_slice((uintptr_t)&job,(uintptr_t)s,plane,add,first,end,s->b_width,s->b_height,
        s->block_max_depth,s->chroma_h_shift,s->chroma_v_shift,p->width,p->height,(int64_t)job.pitch,
        s->keyframe || (s->avctx->debug & 512),slices && s->avmv,s->mv_scale);
}
void ff_vive_snow_predict_plane(SnowContext *s, IDWTELEM *buffer, int plane, int add)
{
    snow_predict_rows(s,NULL,buffer,plane,add,0,(s->b_height << s->block_max_depth)+1);
}
void ff_vive_snow_predict_slice_buffered(SnowContext *s, slice_buffer *sb, IDWTELEM *buffer,
                                         int plane, int add, int y)
{
    snow_predict_rows(s,sb,buffer,plane,add,y,y+1);
}
void ff_vive_snow_predict_window(SnowContext *s, IDWTELEM *residual, uint8_t *pixels,
                                 const uint8_t *weights, int x, int y, int bw, int bh, int w, int h,
                                 int residual_stride, int picture_stride, int weight_stride,
                                 int bx, int by, int add, int absolute, int plane)
{
    SnowSlicePrediction job = {s,NULL,residual,plane,pixels,weights,w,h,picture_stride,residual_stride,absolute};
    vive_snow_predict_window((uintptr_t)&job,(uintptr_t)s,(int64_t)bx,(int64_t)by,(int64_t)x,(int64_t)y,
        s->b_width << s->block_max_depth,s->b_height << s->block_max_depth,
        bw,bh,w,h,(int64_t)picture_stride,weight_stride,add);
}
