/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdio.h>
#include <stdint.h>
#include <string.h>
#include "libavcodec/mpeg12dec.c"
#include "libavcodec/put_bits.h"

static int type_code(PutBitContext *bits, const VLCElem *table, int choice)
{
    int values[12], used = 0;
    for (int i = 0; i < 64; ) {
        int n = table[i].len;
        if (n > 0) {
            values[used++] = i;
            i += 1 << (6 - n);
        } else {
            i++;
        }
    }
    int key = values[choice % used], width = table[key].len;
    put_bits(bits, width, key >> (6 - width));
    return table[key].sym;
}

static void vector(PutBitContext *bits, int fcode, unsigned seed)
{
    unsigned idx = seed % 17;
    put_bits(bits, ff_mpeg12_mbMotionVectorTable[idx][1], ff_mpeg12_mbMotionVectorTable[idx][0]);
    if (idx) {
        put_bits(bits, 1, seed & 1);
        put_bits(bits, fcode-1, (seed >> 3) & ((1u << (fcode-1)) - 1));
    }
}

static void motion(PutBitContext *p, MPVContext *c, int d, int motion_type, unsigned seed)
{
    int frame = c->picture_structure == PICT_FRAME;
    int pairs = (motion_type == 1 && frame) || (motion_type == 2 && !frame) ? 2 : 1;
    for (int j = 0; j < pairs; j++) {
        if (motion_type == 1 || (motion_type == 2 && !frame))
            put_bits(p, 1, (seed >> j) & 1);
        for (int axis = 0; axis < 2; axis++) {
            vector(p, c->mpeg_f_code[d][axis], seed + 7 * axis + 11 * j);
            if (motion_type == 3) {
                int present = (axis + seed) & 1;
                put_bits(p, 1, present);
                if (present)
                    put_bits(p, 1, (seed >> 1) & 1);
            }
        }
    }
}

static void syntax(PutBitContext *p, MPVContext *c, unsigned k)
{
    int intra, kind;
    if (c->pict_type == AV_PICTURE_TYPE_I) {
        int quant = k & 1;
        put_bits(p, 1 + quant, 1);
        kind = MB_TYPE_INTRA | (quant ? MB_TYPE_QUANT : 0);
    } else {
        kind = type_code(p, c->pict_type == AV_PICTURE_TYPE_P ? ff_mb_ptype_vlc : ff_mb_btype_vlc, k >> 2);
    }
    intra = IS_INTRA(kind);
    int frame = c->picture_structure == PICT_FRAME;
    int mt = 2;
    if (!intra && !(kind & MB_TYPE_ZERO_MV) && (!frame || !c->frame_pred_frame_dct)) {
        mt = (k >> 5) & 3;
        put_bits(p, 2, mt);
    }
    if (frame && !c->frame_pred_frame_dct && (intra || HAS_CBP(kind)))
        put_bits(p, 1, (k >> 6) & 1);
    if (IS_QUANT(kind))
        put_bits(p, 5, 1 + k % 31);
    int blocks = c->codec_id == AV_CODEC_ID_MPEG1VIDEO ? 6 : 4 + (1 << c->chroma_format);
    int mask = (1 << blocks) - 1;
    if (intra) {
        if (c->concealment_motion_vectors) {
            if (!frame)
                put_bits(p, 1, k & 1);
            vector(p,c->mpeg_f_code[0][0],k);
            vector(p,c->mpeg_f_code[0][1],k + 5);
            put_bits(p,1,(k >> 3) & 1);
        }
    } else {
        if (!(kind & MB_TYPE_ZERO_MV) && mt)
            for (int d = 0; d < 2; d++)
                if (HAS_MV(kind,d))
                    motion(p, c, d, mt, k + 19*d);
        if (!HAS_CBP(kind))
            return;
        int base = 1 + k % 63, extra = blocks - 6;
        put_bits(p, ff_mpeg12_mbPatTable[base][1], ff_mpeg12_mbPatTable[base][0]);
        mask = (base << extra) | (k & ((1 << extra) - 1));
        if (extra)
            put_bits(p, extra, mask & ((1 << extra) - 1));
    }
    for (int j = 0; j < blocks; j++) if (mask & (1 << (blocks-1-j))) {
        if (intra)
            put_bits(p, j < 4 ? ff_mpeg12_vlc_dc_lum_bits[0] : ff_mpeg12_vlc_dc_chroma_bits[0],
                        j < 4 ? ff_mpeg12_vlc_dc_lum_code[0] : ff_mpeg12_vlc_dc_chroma_code[0]);
        else
            put_bits(p, 2, 2 | ((k + j) & 1));
        const uint16_t (*rl)[2] = c->codec_id == AV_CODEC_ID_MPEG2VIDEO && intra && c->intra_vlc_format ?
                                  ff_mpeg2_vlc_table : ff_mpeg1_vlc_table;
        put_bits(p, rl[112][1], rl[112][0]);
    }
}

int main(void)
{
    uint8_t data[640 + AV_INPUT_BUFFER_PADDING_SIZE];
    uint32_t map[64];
    Mpeg12SliceContext *s = av_mallocz(sizeof(*s));
    MPVContext *c = &s->c;
    c->avctx = avcodec_alloc_context3(NULL);
    c->cur_pic.mb_type = map + 10;
    c->mb_width = 5; c->mb_stride = 8;
    ff_blockdsp_init(&c->bdsp);
    ff_mpeg12_init_vlcs();
    av_log_set_level(AV_LOG_QUIET);
    int valid = 0;
    for (unsigned k = 0; k < 6144; k++) {
        PutBitContext p;
        memset(data, 0, sizeof(data)); init_put_bits(&p, data, 640);
        int mpeg2 = k % 5 != 0;
        c->codec_id = mpeg2 ? AV_CODEC_ID_MPEG2VIDEO : AV_CODEC_ID_MPEG1VIDEO;
        c->pict_type = 1 + k % 3;
        c->chroma_format = mpeg2 ? 1 + (k / 3) % 3 : 1;
        c->chroma_y_shift = c->chroma_format == 1;
        c->picture_structure = mpeg2 ? 1 + (k / 9) % 3 : 3;
        c->progressive_sequence = c->picture_structure == 3 && (k & 32);
        c->frame_pred_frame_dct = c->picture_structure == 3 && (k & 64);
        c->concealment_motion_vectors = !!(k & 128); c->top_field_first = k & 1;
        c->q_scale_type = (k >> 2) & 1; c->qscale = 5 + k % 27;
        c->intra_vlc_format = (k >> 1) & 1; c->intra_dc_precision = k & 3;
        c->mb_intra = k & 1; c->mb_skipped = 0; c->mv_dir = 2; c->mv_type = 2;
        c->interlaced_dct = k & 1; c->mb_x = k & 1; c->mb_y = 1;
        for (int j = 0; j < 64; j++) {
            c->intra_scantable.permutated[j] = 37*j % 64;
            c->intra_matrix[j] = 8+j; c->chroma_intra_matrix[j] = 9+j;
            c->inter_matrix[j] = 78-j; c->chroma_inter_matrix[j] = 103-j;
            map[j] = k & 16 ? MB_TYPE_INTRA : MB_TYPE_FORWARD_MV | MB_TYPE_16x16;
        }
        for (int j=0; j<2; j++) {
            c->full_pel[j] = !mpeg2 && ((k >> j) & 1);
            for (int a=0; a<2; a++) c->mpeg_f_code[j][a] = 1+(k+2*a+j)%6;
        }
        for (int j=0; j<3; j++) s->last_dc[j] = (int)(k%71)-j;
        memset(s->block, 0x2b, sizeof(s->block)); memset(c->block_last_index, 0xfa, sizeof(c->block_last_index));
        for (int d=0; d<2; d++) for (int j=0; j<4; j++) for (int a=0; a<2; a++) {
            c->mv[d][j][a] = (int)(k%7) - 3 - j;
            if (j<2) { c->last_mv[d][j][a] = a ? -7-j : d+j; c->field_select[d][j] = d ^ j; }
        }
        syntax(&p,c,k); flush_put_bits(&p);
        init_get_bits8(&s->gb, data, 640);
        int skip = k % 11 == 0;
        int ret = mpeg_decode_mb(s, &skip);
        valid += ret >= 0;
        int32_t fields[] = { ret, get_bits_count(&s->gb), skip, c->mb_skipped, c->mb_intra, c->interlaced_dct,
                             c->qscale, c->mv_dir, c->mv_type, c->cur_pic.mb_type[c->mb_x + c->mb_y*c->mb_stride] };
        fwrite(fields,sizeof(fields),1,stdout); fwrite(c->mv,sizeof(c->mv),1,stdout);
        fwrite(c->last_mv,sizeof(c->last_mv),1,stdout); fwrite(c->field_select,sizeof(c->field_select),1,stdout);
        fwrite(c->block_last_index,sizeof(c->block_last_index),1,stdout); fwrite(s->last_dc,sizeof(s->last_dc),1,stdout);
        fwrite(s->block,sizeof(s->block),1,stdout);
    }
    fprintf(stderr, "%d accepted and %d rejected I/P/B macroblocks\n",valid,6144-valid);
    avcodec_free_context(&c->avctx); av_free(s);
    return ferror(stdout) || !valid || valid == 6144;
}
