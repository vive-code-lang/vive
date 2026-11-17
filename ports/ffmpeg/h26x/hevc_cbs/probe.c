/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include <stdarg.h>
#include <string.h>
#include "libavutil/intreadwrite.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"
#include "libavcodec/avcodec.h"
#include "libavcodec/cbs_internal.h"
#include "libavcodec/cbs_h265.h"

static int fail_payload_ref, fail_parameter_ref;

/* Only this test's cbs_h265 translation unit redirects these two acquisitions.
 * Other allocations, callbacks and all reference counters are the real ones. */
AVBufferRef *probe_payload_ref(const AVBufferRef *buf)
{
    return fail_payload_ref ? NULL : av_buffer_ref(buf);
}

int probe_parameter_ref(CodedBitstreamContext *ctx, CodedBitstreamUnit *u)
{
    return fail_parameter_ref ? AVERROR(ENOMEM) : ff_cbs_make_unit_refcounted(ctx, u);
}

static void log_message(void *ctx, int level, const char *fmt, va_list args)
{
    if (level <= AV_LOG_WARNING) {
        printf("log%d ", level);
        vprintf(fmt, args);
    }
}

static void state(CodedBitstreamH265Context *c, const CodedBitstreamUnit *u)
{
    printf("state");
#define TABLE(name) do { \
    int active = -1, owner = -1, used = 0; \
    for (int i = 0; i < FF_ARRAY_ELEMS(c->name); i++) { \
        if (!c->name[i]) continue; \
        used++; \
        if (c->name[i] == c->active_##name) active = i; \
        if (u && c->name[i] == u->content_ref) owner = i; \
    } \
    printf(" %d,%d,%d", used, active, owner); \
} while (0)
    TABLE(vps);
    TABLE(sps);
    TABLE(pps);
#undef TABLE
    putchar('\n');
}

static void activate(CodedBitstreamH265Context *s, const CodedBitstreamUnit *u)
{
    if (u->type == HEVC_NAL_VPS) s->active_vps = u->content;
    if (u->type == HEVC_NAL_SPS) s->active_sps = u->content;
    if (u->type == HEVC_NAL_PPS) s->active_pps = u->content;
}

static int is_slice(unsigned type)
{
    return type <= HEVC_NAL_RASL_R || (HEVC_NAL_BLA_W_LP <= type && type <= HEVC_NAL_CRA_NUT);
}

static void written(CodedBitstreamContext *c, CodedBitstreamUnit *u, int capacity)
{
    uint8_t *bytes = av_mallocz(capacity + AV_INPUT_BUFFER_PADDING_SIZE);
    PutBitContext pb;
    init_put_bits(&pb, bytes, capacity);
    int err = c->codec->write_unit(c, u, &pb);
    int bits = put_bits_count(&pb);
    printf("write %d %d %d\n", capacity, err, bits);
    flush_put_bits(&pb);
    fwrite(bytes, 1, (bits + 7) / 8, stdout);
    av_free(bytes);
}

static int units(CodedBitstreamContext *c)
{
    uint8_t record[6];
    while (fread(record, 1, sizeof(record), stdin) == sizeof(record)) {
        unsigned size = AV_RB32(record + 2), mode = record[0];
        CodedBitstreamUnit u = { .type = record[1], .data_size = size };
        CodedBitstreamH265Context *s = c->priv_data;
        u.data_ref = av_buffer_allocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
        if (!u.data_ref || fread(u.data_ref->data, 1, size, stdin) != size) return 1;
        u.data = u.data_ref->data;
        if (mode == 4) {
            ff_cbs_flush(c);
            state(s, NULL);
        } else {
            fail_payload_ref = mode == 2;
            fail_parameter_ref = mode == 3;
            if (mode == 5) av_max_alloc(1);
            int ret = c->codec->read_unit(c, &u);
            av_max_alloc(INT_MAX);
            printf("read %u %u %u %d %d %d %d\n", mode, u.type, size, ret,
                   !!u.content, !!u.content_ref, av_buffer_get_ref_count(u.data_ref));
            if (is_slice(u.type) && u.content) {
                H265RawSlice *p = u.content;
                printf("slice %d %zu %d %td %d\n", p->header.slice_type, p->data_size, p->data_bit_start,
                       p->data ? p->data - u.data : -1, p->data_ref && p->data_ref->buffer == u.data_ref->buffer);
            }
            state(s, &u);
            fail_payload_ref = fail_parameter_ref = 0;
            if (ret == 0 && mode == 1) {
                activate(s, &u);
                written(c, &u, 2);
                written(c, &u, size + 256);
                state(s, &u);
                if (u.type >= HEVC_NAL_VPS && u.type <= HEVC_NAL_PPS) {
                    activate(s, &u);
                    CodedBitstreamUnit borrowed = u;
                    borrowed.content_ref = NULL;
                    fail_parameter_ref = 1;
                    written(c, &borrowed, size + 256);
                    state(s, &u);
                    fail_parameter_ref = 0;
                    written(c, &borrowed, size + 256);
                    state(s, &borrowed);
                    av_refstruct_unref(&borrowed.content_ref);
                }
                if (is_slice(u.type)) {
                    H265RawSlice *p = u.content;
                    p->data = NULL;
                    written(c, &u, size + 256);
                }
            }
            if (mode == 6)
                written(c, &u, 64);
        }
        av_refstruct_unref(&u.content_ref);
        av_buffer_unref(&u.data_ref);
    }
    return ferror(stdin) || ferror(stdout);
}

static void discards(CodedBitstreamContext *c)
{
    static const int levels[] = {-16,-1,0,1,7,8,15,16,23,24,31,32,47,48,49,INT_MAX};
    H265RawSliceHeader h = {0};
    for (unsigned type = 0; type <= 64; type++)
        for (int i = 0; i < FF_ARRAY_ELEMS(levels); i++)
            for (int picture = -1; picture < 4; picture++) {
                CodedBitstreamUnit u = { .type = type, .content = picture < 0 ? NULL : &h };
                h.slice_type = picture;
                int result = c->codec->discarded_unit(c, &u, levels[i]);
                printf("%u %d %d %d\n", type, levels[i], picture, result);
            }
}

int main(int argc, char **argv)
{
    CodedBitstreamContext *c = NULL;
    av_log_set_callback(log_message);
    if (ff_cbs_init(&c, AV_CODEC_ID_HEVC, NULL) < 0 || argc != 2) return 1;
    int err = 0;
    if (!strcmp(argv[1], "units")) err = units(c);
    else if (!strcmp(argv[1], "discards")) discards(c);
    else err = 1;
    ff_cbs_close(&c);
    return err;
}
