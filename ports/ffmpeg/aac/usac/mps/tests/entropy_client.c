/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <stdio.h>
#include "libavcodec/aac/aacdec_usac_mps212.c"

static uint32_t state = 19;
static unsigned draw(void)
{
    state = state * UINT32_C(1664525) + 1013904223;
    return state >> 8;
}

static void write_bits(uint8_t *p, int *pos, unsigned width, unsigned value)
{
    for (int b = width - 1; b >= 0; b--, (*pos)++) {
        int shift = 7 - (*pos & 7);
        p[*pos >> 3] = (p[*pos >> 3] & ~(1 << shift)) | (((value >> b) & 1) << shift);
    }
}

static void record(int family, int id, int phase, int status, GetBitContext *gb,
                   const void *data, size_t size)
{
    int32_t header[] = { family, id, phase, status, get_bits_count(gb), size };
    fwrite(header, sizeof(header), 1, stdout);
    fwrite(data, size, 1, stdout);
}

/* Use every run-length code, including overflow after a complete preceding run. */
static void reshape_codes(int node, unsigned path, int depth, int *serial)
{
    for (int bit = 0; bit < 2; bit++) {
        int symbol = ff_aac_hcod2D_reshape[node][bit];
        unsigned code = (path << 1) | bit;
        if (symbol > 0) {
            reshape_codes(symbol, code, depth + 1, serial);
            continue;
        }
        int length = symbol ? ((-symbol - 1) & 15) + 1 : 2;
        for (int d = -1; d <= 1; d++) {
            uint8_t data[64 + AV_INPUT_BUFFER_PADDING_SIZE] = { 0 };
            int16_t out[48];
            int at = *serial % 7, start = at;
            write_bits(data, &at, depth + 1, code);
            write_bits(data, &at, depth + 1, code);
            memset(out, 0x62, sizeof(out));
            GetBitContext gb;
            init_get_bits(&gb, data, at);
            skip_bits(&gb, start);
            int status = ff_aac_huff_dec_reshape(&gb, out, 2 * length + d);
            record(0, (*serial)++, 0, status, &gb, out, sizeof(out));
        }
    }
}

/* Seed legal FFmpeg storage and vary the transmitted modes independently from
 * the payload. Each second call sees state left by the first, even on error. */
static void entropy_sets(int id)
{
    AACMPSLosslessData ld = { 0 };
    uint8_t data[4096 + AV_INPUT_BUFFER_PADDING_SIZE];
    int kind = id % 3, coarse = (id / 3) & 1, pair = (id / 6) & 1;
    int coding = (id / 12) & 3, resolution = (id / 48) & 3;
    int sets = 1 + draw() % 8, start = draw() % 8;
    int stop = start + 1 + draw() % (MPS_MAX_PARAM_BANDS - start);
    int independent = (id >> 8) & 1, first = draw() % 8;
    int mode[MPS_MAX_PARAM_SETS];
    for (int j = 0; j < MPS_MAX_PARAM_BANDS; j++) {
        ld.last_data[j] = kind ? draw() % 8 : (int)(draw() % 15) - 7;
        for (int s = 0; s < MPS_MAX_PARAM_SETS; s++)
            ld.data[s][j] = (int16_t)draw();
    }
    for (int s = 0; s < MPS_MAX_PARAM_SETS; s++) {
        ld.data_mode[s] = 3; ld.freq_res[s] = 2; ld.coarse_quant[s] = draw() & 1;
        ld.coarse_quant_no[s] = draw() & 1;
    }
    ld.quant_coarse_prev = !coarse;
    for (int phase = 0; phase < 2; phase++) {
        for (unsigned j = 0; j < sizeof(data); j++) data[j] = draw();
        int pos = first;
        for (int s = 0; s < sets; s++) {
            mode[s] = s ? draw() % 4 : 3;
            if (id % 7) mode[s] = 3;
            if ((id % 19 == 0 && !s) || (id % 23 == 0 && s + 1 == sets))
                mode[s] = 2;
            write_bits(data, &pos, 2, mode[s]);
        }
        write_bits(data, &pos, 1, pair);
        write_bits(data, &pos, 1, coarse);
        write_bits(data, &pos, 2, resolution);
        write_bits(data, &pos, 1, coding == 3);
        if (coding != 3) {
            int delta0 = (id >> 5) & 1, delta1 = (id >> 6) & 1;
            if (pair || !independent) write_bits(data, &pos, 1, delta0);
            if (pair && (!delta0 || !independent)) write_bits(data, &pos, 1, delta1);
            write_bits(data, &pos, 1, coding != 0);
            if (coding && pair) write_bits(data, &pos, 1, coding == 2);
        }
        GetBitContext gb;
        int bits = phase && id % 5 == 0 ? first + 1 + draw() % 31 : 4096 * 8;
        init_get_bits(&gb, data, bits);
        skip_bits(&gb, first);
        int status = ff_aac_ec_data_dec(&gb, &ld, kind, id % 7, start, stop,
                                        phase, independent, sets);
        record(1, id, phase, status, &gb, &ld, sizeof(ld));
    }
}

int main(void)
{
    int serial = 0;
    reshape_codes(0, 0, 0, &serial);
    for (int i = 0; i < 4608; i++) entropy_sets(i);
    return ferror(stdout) != 0;
}
