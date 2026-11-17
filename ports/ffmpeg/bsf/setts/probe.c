/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <fenv.h>
#include <inttypes.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/bsf.h"
#include "libavcodec/packet.h"
#include "libavutil/opt.h"

static const struct {
    int64_t pts, dts, duration;
} clock_values[] = {
    { 0, 0, 0 },
    { AV_NOPTS_VALUE, AV_NOPTS_VALUE, 1 },
    { INT64_MIN + 1, -17, 3 },
    { 2010, 13, 7 },
    { 2028, 26, 11 },
    { 901, 808, -3 },
    { 2055, 18, 9 },
    { 10000000000000007LL, 15, 2 },
    { 2244, -14, 18 },
    { -36, 41, 0 },
};

static int fail_reference, fail_shell, allocated, attempted;

AVPacket *setts_test_packet_alloc(void)
{
    ++attempted;
    if (fail_shell && !--fail_shell)
        return NULL;
    AVPacket *p = av_packet_alloc();
    allocated += p != NULL;
    return p;
}

void setts_test_packet_free(AVPacket **packet)
{
    allocated -= *packet != NULL;
    av_packet_free(packet);
}

int setts_test_packet_ref(AVPacket *dst, const AVPacket *src)
{
    if (fail_reference && !--fail_reference)
        return AVERROR(ENOMEM);
    return av_packet_ref(dst, src);
}

static void hex(const uint8_t *p, size_t n)
{
    for (size_t i = 0; i < n; ++i)
        printf("%02x", p[i]);
}

static void dump(const char *what, const AVPacket *p, const AVPacket *alias)
{
    printf("%s %u %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 " %d %d %d/%d %d ",
           what, p->opaque_ref->data[0], p->pts, p->dts, p->duration, p->pos, p->flags,
           p->stream_index, p->time_base.num, p->time_base.den, p->size);
    hex(p->data, p->size);
    printf(":%" PRIuPTR, (uintptr_t)p->opaque);
    for (int i = 0; i < p->side_data_elems; ++i) {
        printf(":%d=", p->side_data[i].type);
        hex(p->side_data[i].data, p->side_data[i].size);
    }
    printf(" %d %d %d\n", p->data == alias->data,
           p->opaque_ref->data == alias->opaque_ref->data,
           p->side_data[0].data != alias->side_data[0].data);
}

static AVPacket *make_packet(int id)
{
    AVPacket *p = av_packet_alloc();
    if (!p || av_new_packet(p, id == 9 ? 0 : id + 2) < 0)
        abort();
    p->pts = clock_values[id].pts;
    p->dts = clock_values[id].dts;
    p->duration = clock_values[id].duration;
    p->pos = 17 * id - 303;
    p->flags = id % 2 ? AV_PKT_FLAG_KEY | AV_PKT_FLAG_DISCARD
                      : AV_PKT_FLAG_CORRUPT | AV_PKT_FLAG_TRUSTED;
    p->stream_index = id % 3;
    p->time_base = (AVRational){ id, 100 + id };
    p->opaque = (void *)(uintptr_t)(200 + id);
    p->opaque_ref = av_buffer_alloc(1);
    if (!p->opaque_ref)
        abort();
    p->opaque_ref->data[0] = id;
    for (int i = 0; i < p->size; ++i)
        p->data[i] = id * 37 + i * 17;
    uint8_t *tag = av_packet_new_side_data(p, AV_PKT_DATA_STRINGS_METADATA, 4);
    uint8_t *skip = av_packet_new_side_data(p, AV_PKT_DATA_SKIP_SAMPLES, 10);
    if (!tag || !skip)
        abort();
    memcpy(tag, (uint8_t[]){ 'i', 0, 'A' + id, 0 }, 4);
    for (int i = 0; i < 10; ++i)
        skip[i] = 31 * i + id;
    return p;
}

int main(int argc, char **argv)
{
    if (argc < 10)
        return 2;
    const char *modes[] = { "nearest", "up", "down", "zero" };
    const int round_modes[] = { FE_TONEAREST, FE_UPWARD, FE_DOWNWARD, FE_TOWARDZERO };
    unsigned mode = 0;
    while (mode < FF_ARRAY_ELEMS(modes) && strcmp(argv[9], modes[mode]))
        ++mode;
    if (mode == FF_ARRAY_ELEMS(modes) || fesetround(round_modes[mode]))
        return 2;
    AVBSFContext *bsf = NULL;
    AVPacket *output = av_packet_alloc();
    AVPacket *held[FF_ARRAY_ELEMS(clock_values)] = { NULL };
    const AVBitStreamFilter *filter = av_bsf_get_by_name("setts");
    if (!filter || !output || av_bsf_alloc(filter, &bsf) < 0)
        return 2;
    bsf->par_in->codec_type = AVMEDIA_TYPE_AUDIO;
    bsf->par_in->codec_id = AV_CODEC_ID_PCM_S16LE;
    bsf->par_in->sample_rate = atoi(argv[8]);
    if (sscanf(argv[5], "%d/%d", &bsf->time_base_in.num, &bsf->time_base_in.den) != 2)
        return 2;
    const char *names[] = { "ts", "duration", "pts", "dts" };
    for (unsigned i = 0; i < FF_ARRAY_ELEMS(names); ++i)
        if (strcmp(argv[i + 1], "-") && av_opt_set(bsf->priv_data, names[i], argv[i + 1], 0) < 0)
            return 2;
    if (!strncmp(argv[6], "raw=", 4)) {
        /* The option parser otherwise rejects these malformed rational fields before init. */
        const AVOption *opt = av_opt_find(bsf->priv_data, "time_base", NULL, 0, 0);
        AVRational *q = (AVRational *)((uint8_t *)bsf->priv_data + opt->offset);
        if (sscanf(argv[6] + 4, "%d/%d", &q->num, &q->den) != 2)
            return 2;
    } else if (strcmp(argv[6], "-") && av_opt_set(bsf->priv_data, "time_base", argv[6], 0) < 0) {
        return 2;
    }
    if (av_opt_set_int(bsf->priv_data, "prescale", atoi(argv[7]), 0) < 0)
        return 2;
    if (argc > 10 && argv[10][0] == '@')
        fail_shell = atoi(argv[10] + 1);
    int rc = av_bsf_init(bsf);
    printf("init %d %d/%d\n", rc, bsf->time_base_out.num, bsf->time_base_out.den);
    if (rc < 0)
        goto done;
    for (int i = 10; i < argc; ++i) {
        const char *op = argv[i];
        if (*op == 'S') {
            int id = atoi(op + 1);
            AVPacket *p = make_packet(id), *alias = av_packet_clone(p);
            if (!alias)
                abort();
            rc = av_bsf_send_packet(bsf, p);
            printf("%s %d %d\n", op, rc, p->opaque_ref != NULL);
            if (!rc) {
                av_packet_free(&held[id]);
                held[id] = alias;
            } else {
                av_packet_free(&alias);
            }
            av_packet_free(&p);
        } else if (*op == 'R') {
            av_packet_unref(output);
            rc = av_bsf_receive_packet(bsf, output);
            printf("R %d %d\n", rc, output->opaque_ref != NULL);
            if (!rc)
                dump("P", output, held[output->opaque_ref->data[0]]);
        } else if (*op == 'E') {
            printf("E %d\n", av_bsf_send_packet(bsf, NULL));
        } else if (*op == 'F') {
            av_bsf_flush(bsf);
            puts("F");
        } else if (*op == 'P' || *op == 'D') {
            const char *opt = *op == 'P' ? "pts" : "dts";
            printf("%s %d\n", op, av_opt_set(bsf->priv_data, opt, op[1] == '-' ? NULL : "99999", 0));
        } else if (*op == '!') {
            fail_reference = atoi(op + 1);
            puts(op);
        } else {
            return 2;
        }
    }
    av_packet_unref(output);
    for (unsigned id = 1; id < FF_ARRAY_ELEMS(held); ++id) {
        if (held[id]) {
            dump("held", held[id], held[id]);
            av_packet_free(&held[id]);
        }
    }
done:
    av_packet_free(&output);
    av_bsf_free(&bsf);
    if (attempted)
        printf("shells %d %d\n", attempted, allocated);
    return 0;
}
