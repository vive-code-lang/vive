/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
/* Test-only declarations inside the original fixed decoder translation unit. */
#include <stdbool.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

void mpa_probe_begin(void);
void mpa_probe_end(void);
void mpa_packet(int64_t, int);
static FILE *record_file;
static int64_t packet_offset;
static int packet_size, packet_number;

void mpa_probe_begin(void)
{
    record_file = fopen(getenv("MPA_COEFFICIENTS"), "w");
    av_assert0(record_file);
}

void mpa_probe_end(void)
{
    fclose(record_file);
    record_file = NULL;
}

void mpa_packet(int64_t offset, int size)
{
    packet_offset = offset;
    packet_size = size;
    ++packet_number;
}

static void mpa_coeff(int gr, int ch, int type, int mixed, int part, int scalefactors,
                      int pairs, int quads, int rewinds, int concealed,
                      int physical_pairs, int physical_quads, const int16_t q[576])
{
    if (!record_file)
        return;
    fprintf(record_file, "{\"input\":%s,\"packet\":%d,\"offset\":%"PRId64",\"size\":%d,"
            "\"gr\":%d,\"ch\":%d,\"block\":%d,\"mixed\":%d,\"part\":%d,\"scalefactor_bits\":%d,"
            "\"pairs\":%d,\"quads\":%d,\"rewinds\":%d,\"concealed\":%d,"
            "\"physical_pairs\":%d,\"physical_quads\":%d,\"coeff\":[",
            getenv("MPA_JSON_INPUT"), packet_number, packet_offset, packet_size, gr, ch,
            type, mixed, part, scalefactors, pairs, quads, rewinds, concealed,
            physical_pairs, physical_quads);
    for (int i=0; i<576; ++i)
        fprintf(record_file, "%s%d", i ? "," : "", q[i]);
    fputs("]}\n", record_file);
}

#if VIVE_SIGNED_WITNESS
bool vive_mp3_huff_pair(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *, uint64_t *);
bool vive_mp3_huff_quad(const uint8_t *, size_t, uint64_t, uint64_t, uint64_t,
                        uint64_t *, uint64_t *);
#endif

/* Read the signed components using a clone of the actual FFmpeg reader.
 * The optional checked reader can only compare; the stock clone owns out. */
static int witness_pair(MPADecodeContext *s, int book, const VLCElem *table, int linbits,
                        int full_end, int16_t *out, int *physical)
{
    GetBitContext copy = s->gb;
    int at = get_bits_count(&copy);
    int code = get_vlc2(&copy, table, 7, 3);
    int values[] = { code >> 5, code & 15 };
    for (int i=0; i<2; ++i) {
        int mag = values[i];
        if (mag == 15)
            mag += get_bitsz(&copy, linbits);
        out[i] = mag && get_bits1(&copy) ? -mag : mag;
    }
    int end = get_bits_count(&copy);
    if (at >= 0 && end <= s->gb.size_in_bits) {
        ++*physical;
#if VIVE_SIGNED_WITNESS
        uint64_t next, x, y;
        av_assert0(vive_mp3_huff_pair(s->gb.buffer, s->gb.size_in_bits >> 3, at,
                   FFMIN(s->gb.size_in_bits, full_end+47), book, &next, &x, &y));
        av_assert0(next == (uint64_t)end && (int64_t)x == out[0] && (int64_t)y == out[1]);
#endif
    }
    return end;
}

static int witness_quad(MPADecodeContext *s, const VLC *vlc, int book, int full_end,
                        int16_t *out, int *physical)
{
    GetBitContext copy = s->gb;
    int at = get_bits_count(&copy);
    int code = get_vlc2(&copy, vlc->table, vlc->bits, 1);
    for (int i=0; i<4; ++i)
        out[i] = code & (8 >> i) ? (get_bits1(&copy) ? -1 : 1) : 0;
    int end = get_bits_count(&copy);
    if (at >= 0 && end <= s->gb.size_in_bits) {
        ++*physical;
#if VIVE_SIGNED_WITNESS
        uint64_t next, values, packed = 0;
        for (int i=0; i<4; ++i)
            packed |= (uint64_t)(uint8_t)out[i] << (8*i);
        av_assert0(vive_mp3_huff_quad(s->gb.buffer, s->gb.size_in_bits >> 3, at,
                   FFMIN(s->gb.size_in_bits, full_end+10), book, &next, &values));
        av_assert0(next == (uint64_t)end && values == packed);
#endif
    }
    return end;
}
