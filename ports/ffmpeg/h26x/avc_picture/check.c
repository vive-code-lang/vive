/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Run the stock implementation and the registered Surface adapter on the
 * same picture addresses. FFmpeg owns the real frames and counted buffers. */
#include <limits.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavcodec/h264dec.h"
#include "libavcodec/h274.h"
#include "libavcodec/hwaccel_internal.h"
#include "libavcodec/threadframe.h"

enum { THREAD_ALLOC = 1, GRAIN_ALLOC };
static int fault, failures, marking_error, hardware_result, grain_result;
static H264Context *active;
static char trace[2048];
static size_t used;

static void event(char tag, int value)
{
    int written = snprintf(trace + used, sizeof(trace) - used, "%c%d(%d,%d,%d,%d) ",
                           tag, value, active ? active->mb_y : 0, active ? active->current_slice : 0,
                           active ? active->poc.prev_poc_msb : 0, active ? active->poc.prev_frame_num : 0);
    if (written < 0 || (size_t)written >= sizeof(trace) - used)
        abort();
    used += written;
}

static int call_thread(ThreadFrame *dst, const ThreadFrame *src, int replace)
{
    if (fault == THREAD_ALLOC)
        av_max_alloc(1);
    int rc = replace ? ff_thread_replace_frame(dst, src) : ff_thread_ref_frame(dst, src);
    av_max_alloc(INT_MAX);
    if (fault == THREAD_ALLOC && rc == AVERROR(ENOMEM))
        failures++;
    event(replace ? 'P' : 'R', rc);
    return rc;
}

static int call_grain_ref(AVFrame *dst, const AVFrame *src)
{
    if (fault == GRAIN_ALLOC)
        av_max_alloc(1);
    int rc = av_frame_ref(dst, src);
    av_max_alloc(INT_MAX);
    if (fault == GRAIN_ALLOC && rc == AVERROR(ENOMEM))
        failures++;
    event('F', rc);
    return rc;
}

static int mark(H264Context *h)
{
    event('M', h == active);
    h->poc.poc_msb += 5;
    h->poc.frame_num += 3;
    h->cur_pic_ptr->recovered |= 4;
    return marking_error;
}

static int end_hw(AVCodecContext *avctx)
{
    event('H', avctx == active->avctx);
    return hardware_result;
}

static int grain(AVFrame *dst, const AVFrame *src, const AVFilmGrainParams *params)
{
    const H264Picture *cur = active->cur_pic_ptr;
    const AVFrameSideData *sd = av_frame_get_side_data(cur->f, AV_FRAME_DATA_FILM_GRAIN_PARAMS);
    event('G', dst == cur->f_grain && src == cur->f && sd && (void *)params == sd->data);
    return grain_result;
}

static void progress(ThreadFrame *tf, int value, int field)
{
    event('T', (tf == &active->cur_pic_ptr->tf && value == INT_MAX) ? field : -1);
}

static void capture_log(void *ignored, int level, const char *format, va_list args)
{
    event('L', level);
    int n = vsnprintf(trace + used, sizeof(trace) - used, format, args);
    if (n < 0 || (size_t)n >= sizeof(trace) - used)
        abort();
    used += n;
}

#define ff_thread_ref_frame(d, s) call_thread(d, s, 0)
#define ff_thread_replace_frame(d, s) call_thread(d, s, 1)
#define av_frame_ref call_grain_ref
#define ff_h264_execute_ref_pic_marking mark
#define ff_h274_apply_film_grain grain
#define ff_thread_report_progress progress
#define ff_h264_unref_picture original_unref
#define ff_h264_ref_picture original_ref
#define ff_h264_replace_picture original_replace
#define ff_h264_set_erpic original_er
#define ff_h264_field_end original_end
#define h264_copy_picture_params original_params
#include "libavcodec/h264_picture.c"
#undef ff_h264_unref_picture
#undef ff_h264_ref_picture
#undef ff_h264_replace_picture
#undef ff_h264_set_erpic
#undef ff_h264_field_end
#undef h264_copy_picture_params
#include "avc_picture_adapter.h"
#undef av_frame_ref

static AVFrame *image[2], *shell[2][2];
static void *anchor[2][10];
static AVCodecContext av;
static H264Picture pictures[2];

static void finalized(AVRefStructOpaque id, void *obj)
{
    event('D', (int)(uintptr_t)id.c);
}

static void *new_anchor(unsigned picture, unsigned member)
{
    return av_refstruct_alloc_ext(64, 0, (void *)(uintptr_t)(1 + 10 * picture + member), finalized);
}

/* A failed frame replacement can leave auxiliary references on a now-empty
 * picture. Observe them before clearing the fixture for the second run. */
static void owned_fields(H264Picture *p, unsigned index, int retain)
{
    void *slot[] = { &p->tf.progress, &p->qscale_table_base, &p->mb_type_base,
                     &p->pps, &p->hwaccel_picture_private, &p->decode_error_flags,
                     &p->motion_val_base[0], &p->motion_val_base[1],
                     &p->ref_index[0], &p->ref_index[1] };
    for (unsigned j = 0; j < FF_ARRAY_ELEMS(slot); j++)
        av_refstruct_replace(slot[j], retain ? anchor[index][j] : NULL);
}

static void setup_picture(unsigned index, int present, unsigned picture_data, int carries_grain)
{
    H264Picture *p = &pictures[index];
    memset(p, 0, sizeof(*p));
    p->f = present < 0 ? NULL : shell[index][0];
    p->f_grain = shell[index][1];
    p->tf.f = p->f;
    /* Preserve uncopied members and set distinct nonzero scalar and array
     * contents. Reinstall all pointer fields that follow this prefix. */
    memset((uint8_t *)p + offsetof(H264Picture, field_poc), index ? 0x3c : 0x17,
           sizeof(*p) - offsetof(H264Picture, field_poc));
    p->pps = NULL;
    p->decode_error_flags = NULL;
    p->needs_fg = carries_grain;
    if (present <= 0)
        return;
    if (av_frame_ref(p->f, image[picture_data]) < 0 ||
        (carries_grain && av_frame_ref(p->f_grain, image[!picture_data]) < 0))
        abort();
    owned_fields(p, index, 1);
    p->tf.owner[0] = p->tf.owner[1] = &av;
    p->qscale_table = p->qscale_table_base + 4;
    p->mb_type = p->mb_type_base + 1;
    for (unsigned i = 0; i < 2; i++)
        p->motion_val[i] = p->motion_val_base[i] + 1;
}

typedef struct {
    int rc;
    H264Picture pictures[2];
    ERPicture er;
    struct { uint8_t *data; int width; int64_t pts; } frames[2][2];
    int refs[2];
    char calls[sizeof(trace)];
} PictureResult;

enum { DROP, REF, REPLACE, SELF, ER };
typedef struct { int op, src, dst, src_grain, dst_grain, fault, same_data, last_owner; } Case;

static void picture_case(PictureResult *r, Case c, int checked)
{
    memset(r, 0, sizeof(*r));
    setup_picture(0, c.src, 0, c.src_grain);
    setup_picture(1, c.dst, !c.same_data, c.dst_grain);
    if (c.last_owner) {
        /* Let the actual hardware, motion, PPS and thread-progress objects
         * finalize inside the operation. Their callbacks record the order. */
        for (unsigned j = 0; j < 10; j++)
            av_refstruct_unref(&anchor[1][j]);
    }
    H264Picture *src = &pictures[0], *dst = &pictures[1];
    fault = c.fault;
    failures = 0;
    trace[used = 0] = 0;
    int (*ref)(H264Picture *, const H264Picture *) = checked ? ff_h264_ref_picture : original_ref;
    int (*replace)(H264Picture *, const H264Picture *) = checked ? ff_h264_replace_picture : original_replace;
    if (c.op == DROP)
        (checked ? ff_h264_unref_picture : original_unref)(dst);
    if (c.op == REF)
        r->rc = ref(dst, src);
    if (c.op == REPLACE || c.op == SELF)
        r->rc = replace(dst, c.op == SELF ? dst : src);
    if (c.op == ER) {
        memset(&r->er, 0x65, sizeof(r->er));
        (checked ? ff_h264_set_erpic : original_er)(&r->er, c.src < 0 ? NULL : src);
    }
    if (c.fault && failures != 1) {
        fprintf(stderr, "fault %d did not reach the allocator (operation %d, result %d)\n",
                c.fault, c.op, r->rc);
        abort();
    }
    fault = 0;
    memcpy(r->pictures, pictures, sizeof(pictures));
    for (unsigned i = 0; i < 2; i++) {
        r->refs[i] = av_buffer_get_ref_count(image[i]->buf[0]);
        for (unsigned j = 0; j < 2; j++) {
            AVFrame *f = shell[i][j];
            r->frames[i][j].data = f->data[0];
            r->frames[i][j].width = f->width;
            r->frames[i][j].pts = f->pts;
        }
    }
    strcpy(r->calls, trace);
    for (unsigned i = 0; i < 2; i++) {
        original_unref(&pictures[i]);
        owned_fields(&pictures[i], i, 0);
        av_frame_unref(shell[i][0]);
        av_frame_unref(shell[i][1]);
    }
    for (unsigned i = 0; i < 2; i++)
        for (unsigned j = 0; j < 10; j++)
            if (!anchor[i][j])
                anchor[i][j] = new_anchor(i, j);
            else if (!av_refstruct_exclusive(anchor[i][j])) {
                fprintf(stderr, "retained anchor %u/%u after op %d fault %d checked %d\n", i,j,c.op,c.fault,checked);
                abort();
            }
}

static int picture_cases(void)
{
    static const Case cases[] = {
        {DROP, 0,-1}, {DROP, 0,0}, {DROP, 0,1}, {DROP, 0,1,0,1},
        {REF,1,0}, {REF,1,0,1}, {REF,1,0,1,0,THREAD_ALLOC}, {REF,1,0,1,0,GRAIN_ALLOC},
        {REPLACE,-1,1}, {REPLACE,0,1,0,1}, {REPLACE,1,0}, {REPLACE,1,1,1,1},
        {REPLACE,1,1,0,1}, {REPLACE,1,1,1,0}, {REPLACE,1,1,1,1,0,1},
        {REPLACE,1,1,1,1,THREAD_ALLOC}, {REPLACE,1,1,1,1,GRAIN_ALLOC},
        {SELF,0,1,0,1}, {ER,-1,0}, {ER,1,0,1},
        {DROP,0,1,0,1,0,0,1}, {REPLACE,1,1,1,1,0,0,1},
    };
    for (size_t i = 0; i < FF_ARRAY_ELEMS(cases); i++) {
        PictureResult a, b;
        picture_case(&a, cases[i], 0);
        picture_case(&b, cases[i], 1);
        if (memcmp(&a, &b, sizeof(a))) {
            fprintf(stderr, "picture case %zu, stock %d [%s], Surface %d [%s]\n", i,a.rc,a.calls,b.rc,b.calls);
            return 1;
        }
    }
    printf("%zu picture transfers, releases and concealment views matched stock\n", FF_ARRAY_ELEMS(cases));
    return 0;
}

static int field_cases(void)
{
    static H264Context h, initial, expected;
    static const FFHWAccel hw = { .end_frame = end_hw };
    unsigned cases = 0;
    for (unsigned flags = 0; flags < 16; flags++) {
        for (unsigned field = 0; field < 5; field++) {
            for (unsigned service = 0; service < 7; service++) {
                memset(&h, 0, sizeof(h));
                active = &h;
                h.avctx = &av;
                av.active_thread_type = flags & 1 ? FF_THREAD_FRAME : 0;
                av.hwaccel = service == 1 || service == 2 || service == 6 ? &hw.p : NULL;
                h.droppable = !!(flags & 2);
                marking_error = flags & 4 ? AVERROR_INVALIDDATA : 0;
                int setup = !!(flags & 8);
                h.picture_structure = field == 0 ? PICT_FRAME : field <= 2 ? PICT_TOP_FIELD : PICT_BOTTOM_FIELD;
                h.first_field = field & 1;
                h.current_slice = 19;
                h.mb_y = 37;
                h.poc.frame_num = 35;
                h.poc.frame_num_offset = 14;
                h.poc.poc_lsb = 26;
                h.poc.poc_msb = 28;
                h.cur_pic_ptr = &h.DPB[0];
                h.cur_pic_ptr->f = image[service == 4 || service == 5];
                h.cur_pic_ptr->f_grain = shell[0][1];
                h.cur_pic_ptr->tf.f = h.cur_pic_ptr->f;
                h.cur_pic_ptr->needs_fg = service >= 3;
                hardware_result = service == 2 ? AVERROR_EXTERNAL : 0;
                grain_result = service == 5 ? AVERROR_INVALIDDATA : 0;
                initial = h;
                trace[used = 0] = 0;
                int a = original_end(&h, NULL, setup);
                expected = h;
                char oracle[sizeof(trace)];
                strcpy(oracle, trace);
                h = initial;
                trace[used = 0] = 0;
                int b = ff_h264_field_end(&h, NULL, setup);
                if (a != b || memcmp(&h,&expected,sizeof(h)) || strcmp(oracle,trace)) {
                    fprintf(stderr, "field case %u/%u/%u, stock %d [%s], Surface %d [%s]\n",
                            flags,field,service,a,oracle,b,trace);
                    return 1;
                }
                cases++;
            }
        }
    }
    active = NULL;
    printf("%u field completions matched stock state, callback order, diagnostics and status\n", cases);
    return 0;
}

int main(void)
{
    av_log_set_callback(capture_log);
    for (unsigned i = 0; i < 2; i++) {
        image[i] = av_frame_alloc();
        image[i]->format = AV_PIX_FMT_GRAY8;
        image[i]->width = 16;
        image[i]->height = 16;
        image[i]->pts = 317 + i;
        if (av_frame_get_buffer(image[i], 0) < 0 ||
            !av_frame_new_side_data(image[i], AV_FRAME_DATA_A53_CC, 16))
            abort();
        shell[i][0] = av_frame_alloc();
        shell[i][1] = av_frame_alloc();
        for (unsigned j = 0; j < 10; j++)
            anchor[i][j] = new_anchor(i, j);
    }
    if (!av_frame_new_side_data(image[1], AV_FRAME_DATA_FILM_GRAIN_PARAMS, sizeof(AVFilmGrainParams)))
        abort();
    int rc = picture_cases() || field_cases();
    for (unsigned i = 0; i < 2; i++) {
        av_frame_free(&image[i]);
        av_frame_free(&shell[i][0]);
        av_frame_free(&shell[i][1]);
        for (unsigned j = 0; j < 10; j++)
            av_refstruct_unref(&anchor[i][j]);
    }
    return rc;
}
