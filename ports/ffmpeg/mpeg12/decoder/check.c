/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdarg.h>
#include <stdio.h>
#include <string.h>
#include "libavcodec/mpeg12dec.c"

static void diagnostic(void *context, int level, const char *fmt, va_list args)
{
    fwrite(&level, sizeof(level), 1, stdout);
    vfprintf(stdout, fmt, args);
}

static void output(const Mpeg1Context *m, const AVCodecContext *av, int ret, int bit)
{
    const MPVContext *s = &m->slice.c;
    int64_t row[] = {
        ret, bit, s->pict_type, s->width, s->height, s->codec_id, av->codec_id, av->rc_buffer_size,
        s->low_delay, s->progressive_sequence, s->progressive_frame, s->chroma_format, s->picture_structure,
        s->first_field, s->frame_pred_frame_dct, s->intra_dc_precision, s->top_field_first, s->concealment_motion_vectors,
        s->q_scale_type, s->intra_vlc_format, s->alternate_scan, s->repeat_first_field, s->chroma_420_type,
        s->full_pel[0], s->full_pel[1], s->mpeg_f_code[0][0], s->mpeg_f_code[0][1], s->mpeg_f_code[1][0], s->mpeg_f_code[1][1],
        m->vbv_delay, m->aspect_ratio_info, m->frame_rate_index, m->bit_rate, m->frame_rate_ext.num, m->frame_rate_ext.den,
        m->timecode_frame_start, m->closed_gop, m->pan_scan.width, m->pan_scan.height, av->profile, av->level,
        av->color_primaries, av->color_trc, av->colorspace,
    };
    fwrite(row, sizeof(row), 1, stdout);
    fwrite(s->intra_matrix, sizeof(s->intra_matrix), 1, stdout);
    fwrite(s->inter_matrix, sizeof(s->inter_matrix), 1, stdout);
    fwrite(s->chroma_intra_matrix, sizeof(s->chroma_intra_matrix), 1, stdout);
    fwrite(s->chroma_inter_matrix, sizeof(s->chroma_inter_matrix), 1, stdout);
    fwrite(s->intra_scantable.permutated, sizeof(s->intra_scantable.permutated), 1, stdout);
    fwrite(m->pan_scan.position, sizeof(m->pan_scan.position), 1, stdout);
}

int main(void)
{
    uint8_t data[320 + AV_INPUT_BUFFER_PADDING_SIZE];
    uint32_t rng = 31007;
    AVCodecContext *av = avcodec_alloc_context3(NULL);
    Mpeg1Context *m = av_mallocz(sizeof(*m));
    av->priv_data = m;
    m->slice.c.avctx = av;
    av_log_set_level(AV_LOG_DEBUG);
    av_log_set_callback(diagnostic);
    for (int i = 0; i < 64; i++)
        m->slice.c.idsp.idct_permutation[i] = (i * 37) & 63;
    for (int k = 0; k < 768; k++) {
        int size = k % 4 ? 2 + (k * 29) % 318 : k % 17;
        memset(data, 0, sizeof(data));
        for (int i = 0; i < size; i++) {
            rng = 1664525 * rng + 1013904223u;
            data[i] = rng >> 24;
        }
        if (!(k % 5) && size > 12)
            memset(data + 7, 0, size - 7);
        av->err_recognition = k & 1 ? AV_EF_EXPLODE | AV_EF_BITSTREAM : 0;
        av->flags = k & 2 ? AV_CODEC_FLAG_LOW_DELAY : 0;
        av->debug = k & 4 ? FF_DEBUG_PICT_INFO : 0;
        m->slice.c.context_initialized = k & 1;
        int ret = mpeg1_decode_sequence(av, data, size);
        output(m, av, ret, 0);
        ret = mpeg1_decode_picture(av, data, size);
        output(m, av, ret, 0);
        for (int op = 0; op < 5; op++) {
            GetBitContext gb;
            init_get_bits8(&gb, data, size);
            skip_bits(&gb, k & 7);
            ret = 0;
            switch (op) {
            case 0: mpeg_decode_sequence_extension(m, &gb); break;
            case 1: mpeg_decode_sequence_display_extension(m, &gb); break;
            case 2: mpeg_decode_picture_display_extension(m, &gb); break;
            case 3: mpeg_decode_quant_matrix_extension(&m->slice.c, &gb); break;
            case 4: if (k % 3 == 0) m->slice.c.pict_type = 0;
                    ret = mpeg_decode_picture_coding_extension(m, &gb); break;
            }
            output(m, av, ret, get_bits_count(&gb));
        }
        ret = mpeg_decode_gop(av, data, size);
        output(m, av, ret, 0);
    }
    av->priv_data = NULL;
    av_free(m);
    avcodec_free_context(&av);
    return ferror(stdout);
}
