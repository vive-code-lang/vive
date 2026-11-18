/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavutil/avassert.h"
#include "libavutil/mem.h"
#include "libavcodec/mjpeg_parser.c"
#define jpeg_parse selected_parse
#include "mjpeg_parser_adapter.h"
#undef jpeg_parse

static unsigned seed = 0x4652414d;
static unsigned draw(void)
{
    seed ^= seed << 13; seed ^= seed >> 17; return seed ^= seed << 5;
}

static int boundaries;
static void compare_boundary(const uint8_t *data, int length, int state, int found, int pending)
{
    MJPEGParserContext m = {0};
    uint64_t next, s, f, n;
    m.pc.state = state; m.pc.frame_start_found = found; m.size = pending;
    int native = find_frame_end(&m, data, length);
    av_assert0(vive_jpeg_parser_boundary(data, length, (uint32_t)state, found, (int64_t)pending,
                                         &next, &s, &f, &n));
    av_assert0((int)next == native && (uint32_t)s == m.pc.state && (int)f == m.pc.frame_start_found &&
               (int)n == m.size);
    boundaries += native != END_NOT_FOUND;
}

static unsigned calls, frames, split, borrowed;
static int parse_pair(AVCodecParserContext *left, AVCodecParserContext *right,
                      const uint8_t *data, int length, int *produced)
{
    const uint8_t *a = NULL, *b = NULL;
    int na = -1, nb = -1;
    int x = jpeg_parse(left, NULL, &a, &na, data, length);
    int y = selected_parse(right, NULL, &b, &nb, data, length);
    av_assert0(x == y && na == nb && !!a == !!b && (!na || !memcmp(a, b, na)));
    uintptr_t off = (uintptr_t)a - (uintptr_t)data;
    if (a && off <= (unsigned)length) {
        av_assert0(b == data + off);
        borrowed++;
    }
    const MJPEGParserContext *s = left->priv_data, *t = right->priv_data;
    av_assert0(s->size == t->size && s->pc.state == t->pc.state &&
               s->pc.frame_start_found == t->pc.frame_start_found && s->pc.index == t->pc.index &&
               s->pc.overread == t->pc.overread && s->pc.overread_index == t->pc.overread_index);
    calls++; frames += na > 0; split += x < 0; *produced = na;
    return x;
}

int main(void)
{
    const uint32_t prefixes[] = { 0, 255, 0xffd8, 0xffd8ff, 0xffd9ff, 0xffe0, 0xffc4ff,
                                  0xffd9, 0xffffffff, 0xfffeff, 0xffd8ffc0 };
    uint8_t bytes[1024 + AV_INPUT_BUFFER_PADDING_SIZE] = {0};
    for (unsigned id = 0; id < 131072; id++) {
        int len = id % 257;
        for (int i = 0; i < len; i++) bytes[i] = draw();
        for (int i = id % 11; i + 5 < len; i += 31) {
            const uint8_t mark[] = { 255, 216, 255, 0xc0 + (draw() % 64), 0, 3 };
            memcpy(bytes + i, mark, sizeof(mark));
        }
        int state = id % 8 ? prefixes[id % FF_ARRAY_ELEMS(prefixes)] : draw();
        int pending = id % 6 == 1 ? -1 : id % 6 > 3 ? (int)(draw() % 512) : 0;
        compare_boundary(bytes, len, state, id & 1, pending);
    }
    for (unsigned id = 0; id < 128; id++) {
        size_t end = 0;
        for (unsigned pic = 0; pic < 12; pic++) {
            unsigned n = (draw() % 40) + 1;
            const uint8_t marker[] = { 255, 216, 255, 224, 0, n + 2 };
            memcpy(bytes + end, marker, sizeof(marker)); end += sizeof(marker);
            for (unsigned i = 0; i < n; i++) bytes[end++] = i % 4 == 0 ? 255 : draw();
            bytes[end++] = 255; bytes[end++] = 217;
        }
        MJPEGParserContext l = {0}, r = {0};
        AVCodecParserContext lp = { .priv_data = &l }, rp = { .priv_data = &r };
        lp.flags = rp.flags = id % 7 == 0 ? PARSER_FLAG_COMPLETE_FRAMES : 0;
        size_t base = 0;
        while (base < end) {
            unsigned amt = FFMIN((id % 19) + 1, end - base);
            size_t cursor = 0;
            while (cursor < amt) {
                int out, used = parse_pair(&lp, &rp, bytes + base + cursor, amt - cursor, &out);
                av_assert0(used > 0 || out);
                if (used > 0) cursor += used;
            }
            base += amt;
        }
        int out;
        parse_pair(&lp, &rp, bytes + end, 0, &out);
        av_freep(&l.pc.buffer); av_freep(&r.pc.buffer);
    }
    av_assert0(boundaries && frames && split && borrowed);
    printf("131072 framing windows, %d boundaries; %u parser calls, %u outputs, %u split prefixes, "
           "%u borrowed outputs\n", boundaries, calls, frames, split, borrowed);
}
