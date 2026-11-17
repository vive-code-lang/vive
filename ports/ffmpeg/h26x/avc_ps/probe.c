/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "libavcodec/h264_ps.h"
#include "libavutil/log.h"
#include "libavutil/mem.h"
#include "libavutil/refstruct.h"

static void block(int tag, const void *bytes, size_t size)
{
    uint32_t heading[] = {tag, size};
    if (fwrite(heading, sizeof(heading), 1, stdout) != 1 ||
        (size && fwrite(bytes, size, 1, stdout) != 1))
        exit(2);
}

static void log_message(void *context, int level, const char *fmt, va_list args)
{
    char text[2048];
    int length = vsnprintf(text, sizeof(text), fmt, args);
    if (length < 0 || length >= sizeof(text))
        exit(3);
    block(100 + level, text, length);
}

typedef struct Objects {
    const void *item[MAX_PPS_COUNT + MAX_SPS_COUNT + 8];
    int count;
} Objects;

static int index_of(Objects *objects, const void *p)
{
    if (!p)
        return 0;
    for (int i = 0; i < objects->count; ++i)
        if (objects->item[i] == p)
            return i + 1;
    objects->item[objects->count++] = p;
    return objects->count;
}

typedef struct Probe {
    H264ParamSets ps;
    const SPS *held_sps;
    const PPS *held_pps;
    uintptr_t previous_sps[MAX_SPS_COUNT];
    uintptr_t previous_pps[MAX_PPS_COUNT];
} Probe;

/* Object IDs depend only on reachability from the public and retained
 * references. A negative slot ID marks a new allocation at the same slot. */
static int slot(Objects *objects, const void *pointer, uintptr_t *previous)
{
    uintptr_t current = (uintptr_t)pointer;
    int id = index_of(objects, pointer);
    int result = current == *previous ? id : -id;
    *previous = current;
    return result;
}

static void snapshot(Probe *p, int status, int cursor)
{
    Objects sequences = {0}, pictures = {0};
    int slots[MAX_SPS_COUNT + MAX_PPS_COUNT + 8], n = 0;
    slots[n++] = status;
    slots[n++] = cursor;
    H264ParamSets *ps = &p->ps;
    for (int i = 0; i < MAX_SPS_COUNT; ++i)
        slots[n++] = slot(&sequences, ps->sps_list[i], &p->previous_sps[i]);
    for (int i = 0; i < MAX_PPS_COUNT; ++i)
        slots[n++] = slot(&pictures, ps->pps_list[i], &p->previous_pps[i]);
    slots[n++] = index_of(&sequences, ps->sps);
    slots[n++] = index_of(&sequences, p->held_sps);
    slots[n++] = index_of(&pictures, ps->pps);
    slots[n++] = index_of(&pictures, p->held_pps);
    slots[n++] = ps->overread_warning_printed[0];
    slots[n++] = ps->overread_warning_printed[1];
    block(1, slots, sizeof(slots));

    for (int i = 0; i < pictures.count; ++i) {
        const PPS *pps = pictures.item[i];
        int links[14] = {index_of(&sequences, pps->sps), av_refstruct_exclusive(pps)};
        for (int j = 0; j < 6; ++j) {
            links[2 + j] = pps->dequant4_coeff[j] ? -2 : -1;
            links[8 + j] = pps->dequant8_coeff[j] ? -2 : -1;
            for (int k = 0; k < 6; ++k) {
                if (pps->dequant4_coeff[j] == pps->dequant4_buffer[k])
                    links[2 + j] = k;
                if (pps->dequant8_coeff[j] == pps->dequant8_buffer[k])
                    links[8 + j] = k;
            }
        }
        block(2, pps, offsetof(PPS, dequant4_coeff));
        block(3, links, sizeof(links));
    }
    for (int i = 0; i < sequences.count; ++i) {
        const SPS *sps = sequences.item[i];
        int exclusive = av_refstruct_exclusive(sps);
        block(4, sps, sizeof(*sps));
        block(5, &exclusive, sizeof(exclusive));
    }
    block(0, NULL, 0);
    fflush(stdout);
}

int main(void)
{
    Probe p = {0};
    AVCodecContext *c = avcodec_alloc_context3(NULL);
    int h[7];
    if (!c)
        return 1;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(log_message);
    while (fread(h, sizeof(h), 1, stdin) == 1) {
        const int op = h[0], size = h[1], bits = h[2], start = h[3];
        const int arg = h[4], flags = h[5], id = h[6];
        int ret = 0, pos = 0;
        switch (op) {
        case 7:
        case 8: {
            uint8_t *data = av_mallocz(size + AV_INPUT_BUFFER_PADDING_SIZE);
            GetBitContext gb;
            if (!data || fread(data, 1, size, stdin) != size ||
                init_get_bits(&gb, data, bits) < 0)
                return 2;
            skip_bits_long(&gb, start);
            c->flags2 = flags & 1 ? AV_CODEC_FLAG2_IGNORE_CROP : 0;
            c->strict_std_compliance = flags & 2 ? FF_COMPLIANCE_STRICT : FF_COMPLIANCE_NORMAL;
            c->codec_tag = flags & 4 ? MKTAG('S', 'M', 'V', '2') : 0;
            c->debug = flags & 16 ? FF_DEBUG_PICT_INFO : 0;
            if (flags & 8)
                av_max_alloc(1);
            ret = op == 7 ? ff_h264_decode_seq_parameter_set(&gb, c, &p.ps, arg)
                          : ff_h264_decode_picture_parameter_set(&gb, c, &p.ps, arg);
            if (flags & 8)
                av_max_alloc(INT_MAX);
            pos = get_bits_count(&gb);
            av_free(data);
            break;
        }
        case 1: /* Simulate a decoder keeping the active PPS and its SPS. */
            av_refstruct_replace(&p.ps.pps, p.ps.pps_list[id]);
            p.ps.sps = p.ps.pps ? p.ps.pps->sps : NULL;
            break;
        case 2:
            av_refstruct_replace(&p.held_sps, p.ps.sps_list[id]);
            break;
        case 3:
            av_refstruct_replace(&p.held_pps, p.ps.pps_list[id]);
            break;
        case 4:
            ff_h264_ps_uninit(&p.ps);
            break;
        case 5:
            av_refstruct_unref(&p.held_sps);
            av_refstruct_unref(&p.held_pps);
            break;
        default: return 2;
        }
        snapshot(&p, ret, pos);
    }
    ff_h264_ps_uninit(&p.ps);
    av_refstruct_unref(&p.held_sps);
    av_refstruct_unref(&p.held_pps);
    avcodec_free_context(&c);
    return ferror(stdin) || ferror(stdout);
}
