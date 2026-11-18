/* SPDX-License-Identifier: LGPL-2.1-or-later */
#define ff_snow_pred_block traced_prediction
#define decode_blocks stock_decode_blocks
#define predict_slice_buffered stock_predict_slice
#include "libavcodec/snowdec.c"
#undef decode_blocks
#undef predict_slice_buffered
#include "snow_decoder.h"
#include "entropy_adapter.h"

static SnowContext *vsd_context(uint64_t h) { return (SnowContext *)(uintptr_t)h; }
#include "../snow_motion/picture_adapter.h"
#include "blocks_adapter.h"
#undef ff_snow_pred_block

static uint32_t rng = 0x15eada71;
static unsigned next(void) { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }

static int check_trees(void)
{
    SnowContext contexts[2] = { 0 };
    AVCodecContext av = { 0 };
    BlockNode grid[2][256];
    unsigned accepted = 0, rejected = 0, splits = 0;
    for (unsigned ref = 0; ref < MAX_REF_FRAMES; ref++)
        for (unsigned previous = 0; previous < MAX_REF_FRAMES; previous++)
            ff_scale_mv_ref[ref][previous] = 256*(ref + 1)/(previous + 1);
    for (unsigned trial = 0; trial < 1536; trial++) {
        SnowContext *a = &contexts[0], *b = &contexts[1];
        uint8_t buf[97 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
        for (unsigned i = 0; i < 97; i++)
            buf[i] = trial % 13 == 0 ? 255 : trial % 17 == 0 ? 0 : next();
        int size = 2 + next() % 96;
        ff_init_range_decoder(&a->c, buf, size);
        ff_build_rac_states(&a->c, 0.05*(1LL << 32), 248);
        for (unsigned i = 0; i < sizeof(a->block_state); i++)
            a->block_state[i] = trial & 1 ? 128 : 1 + next() % 255;
        a->avctx = &av;
        a->b_width = 1 + next() % 4; a->b_height = 1 + next() % 4;
        a->block_max_depth = trial % 3; a->keyframe = trial % 11 == 0;
        a->ref_frames = 1 + next() % 8; a->nb_planes = trial % 4 ? 3 : 1;
        b->c = a->c;
        memcpy(b->block_state, a->block_state, sizeof(b->block_state));
        b->avctx = &av; b->b_width = a->b_width; b->b_height = a->b_height;
        b->block_max_depth = a->block_max_depth; b->keyframe = a->keyframe;
        b->ref_frames = a->ref_frames; b->nb_planes = a->nb_planes;
        memset(grid, 0, sizeof(grid));
        a->block = grid[0]; b->block = grid[1];
        int stock = stock_decode_blocks(a), checked = decode_blocks(b);
        if (stock != checked || memcmp(a->block, b->block, sizeof(grid[0])) ||
            memcmp(a->block_state, b->block_state, sizeof(a->block_state)) ||
            a->c.low != b->c.low || a->c.range != b->c.range ||
            a->c.overread != b->c.overread || a->c.bytestream != b->c.bytestream) {
            fprintf(stderr,"Snow tree %u: status %d/%d, input %td/%td, overread %d/%d\n",
                    trial,stock,checked,a->c.bytestream-buf,b->c.bytestream-buf,a->c.overread,b->c.overread);
            return 1;
        }
        accepted += stock == 0; rejected += stock < 0;
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(grid[0]); i++) splits += grid[0][i].level != 0;
    }
    printf("1536 block trees: %u accepted, %u rejected, %u grid cells from split branches\n",
           accepted,rejected,splits);
    return 0;
}

typedef struct Trace {
    int at, offset, x, y, w, h, plane;
} Trace;
static Trace trace[2][1024];
static int side, trace_len[2];

void traced_prediction(SnowContext *s, uint8_t *dst, uint8_t *scratch, ptrdiff_t stride,
                       int x, int y, int w, int h, const BlockNode *b,
                       int plane, int pw, int ph)
{
    trace[side][trace_len[side]++] = (Trace){ b-s->block, dst-scratch, x, y, w, h, plane };
    for (int row = 0; row < h; row++)
        for (int col = 0; col < w; col++)
            dst[row*stride + col] = (b->type & BLOCK_INTRA) ? b->color[plane] :
                (b->mx + 13*b->my + 17*b->ref + 3*(x + col) + y + row);
}

static int check_prediction(void)
{
    SnowContext s = { 0 };
    AVCodecContext av = { 0 };
    AVFrame frame = { 0 };
    BlockNode grid[256];
    uint8_t pixels[2][160 * 65], scratch[7 * 16 * 160];
    IDWTELEM residual[2][65 * 65], *rows[65];
    AVMotionVector vectors[2][256];
    int events = 0, vector_count = 0;
    s.avctx = &av; s.current_picture = &frame; s.scratchbuf = scratch;
    s.block = grid; s.dwt.inner_add_yblock = ff_snow_inner_add_yblock; s.sb.line = rows;
    for (unsigned trial = 0; trial < 768; trial++) {
        int plane = trial % 3, flat = trial % 4 == 0, add = flat || (trial & 1);
        s.chroma_h_shift = s.chroma_v_shift = next() % 3;
        s.block_max_depth = trial & 1;
        s.b_width = 1 + next() % 4; s.b_height = 1 + next() % 4;
        s.keyframe = trial % 7 == 0; av.debug = trial % 13 == 0 ? 512 : 0;
        s.mv_scale = 1 + next() % 256;
        int scale = plane ? s.chroma_h_shift : 0;
        int w = FFMAX(1, (16*s.b_width - (int)(next()%12)) >> scale);
        int h = FFMAX(1, (16*s.b_height - (int)(next()%12)) >> scale);
        s.plane[plane].width = w; s.plane[plane].height = h;
        frame.linesize[plane] = trial % 5 ? 160 : 96;
        int count = (s.b_width*s.b_height) << (2*s.block_max_depth);
        for (int i = 0; i < count; i++) {
            BlockNode b = { .mx = next(), .my = next(), .ref = next() % 8, .type = next() % 4,
                            .color = { next(), next(), next() } };
            grid[i] = i && (next() & 1) ? grid[next() % i] : b;
        }
        for (unsigned i = 0; i < FF_ARRAY_ELEMS(residual[0]); i++) residual[0][i] = next();
        memcpy(residual[1], residual[0], sizeof(residual[0]));
        memset(pixels, 0xcc, sizeof(pixels)); memset(vectors, 0xa5, sizeof(vectors));
        int vector_end[2];
        int custom = trial % 3 == 2;
        int bw = (16 >> s.block_max_depth) >> scale, bh = bw;
        int cols = s.b_width << s.block_max_depth, lines = s.b_height << s.block_max_depth;
        int bx = (int)(next() % (cols+1)) - 1, by = (int)(next() % (lines+1)) - 1;
        int sx = bx*bw+bw/2, sy = by*bh+bh/2, absolute = trial&1;
        int rp = absolute ? (trial % 5 == 0 ? 0:w) : 2*bw;
        uint8_t weights[4*MB_SIZE*MB_SIZE];
        for (int k=0; k<4*bw*bw; k++) weights[k]=next();

        for (side = 0; side < 2; side++) {
            trace_len[side] = 0; s.avmv = trial % 5 ? vectors[side] : NULL; s.avmv_index = 0;
            frame.data[plane] = pixels[side]; s.spatial_idwt_buffer = residual[side];
            for (int y = 0; y < h; y++) rows[y] = residual[side] + (h-y-1)*w;
            if (custom) {
                if (side) ff_vive_snow_predict_window(&s,residual[side],pixels[side],weights,
                    sx,sy,bw,bh,w,h,rp,frame.linesize[plane],2*bw,bx,by,add,absolute,plane);
                else add_yblock(&s,0,NULL,residual[side],pixels[side],weights,sx,sy,bw,bh,w,h,
                    rp,frame.linesize[plane],2*bw,bx,by,add,absolute,plane);
            } else if (flat) {
                if (side) snow_predict_debug_plane(&s, plane);
                else predict_plane(&s, residual[side], plane, add);
            } else {
                int end = s.b_height << s.block_max_depth;
                for (int y = 0; y <= end; y++) {
                    if (side) predict_slice_buffered(&s, &s.sb, residual[side], plane, add, y);
                    else stock_predict_slice(&s, &s.sb, residual[side], plane, add, y);
                }
            }
            vector_end[side] = s.avmv_index;
        }
        if (trace_len[0] != trace_len[1] || memcmp(trace[0],trace[1],trace_len[0]*sizeof(Trace)) ||
            vector_end[0] != vector_end[1] || memcmp(vectors[0],vectors[1],sizeof(vectors[0])) ||
            memcmp(pixels[0],pixels[1],sizeof(pixels[0])) ||
            memcmp(residual[0],residual[1],sizeof(residual[0]))) {
            fprintf(stderr,"Snow picture %u plane %d (%dx%d, flat %d, add %d): calls %d/%d, vectors %d/%d\n",
                    trial,plane,w,h,flat,add,trace_len[0],trace_len[1],vector_end[0],vector_end[1]);
            return 1;
        }
        events += trace_len[0]; vector_count += vector_end[0];
    }
    printf("768 pictures: %d block predictions and %d motion-vector side-data entries\n",events,vector_count);
    return 0;
}

int main(void)
{
    av_log_set_level(AV_LOG_QUIET);
    return check_trees() || check_prediction();
}
