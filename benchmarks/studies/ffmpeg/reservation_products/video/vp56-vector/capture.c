// SPDX-License-Identifier: LGPL-2.1-or-later
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void record_predictor(const VP56Context *s, int row, int col, VP56Frame reference,
                             int previous_rank, int context)
{
    static unsigned calls[3];
    static FILE *output;
    if (calls[reference]++ % (reference == VP56_FRAME_PREVIOUS ? 257 : 7)) return;
    if (!output) {
        output = fopen(getenv("VIVE_VECTOR_CAPTURE"), "w");
        if (!output) abort();
        fprintf(output, "layout %zu %zu %zu %zu", sizeof(VP56Macroblock), offsetof(VP56Macroblock,type),
                offsetof(VP56Macroblock,mv), sizeof(ff_vp56_reference_frame[0]));
        for (int rank = 0; rank < 12; ++rank)
            fprintf(output, " %d %d", ff_vp56_candidate_predictor_pos[rank][0], ff_vp56_candidate_predictor_pos[rank][1]);
        for (int kind = 0; kind < 10; ++kind) fprintf(output, " %d", ff_vp56_reference_frame[kind]);
        fputc('\n', output);
    }
    uint32_t first, second;
    memcpy(&first, &s->vector_candidate[0], 4);
    memcpy(&second, &s->vector_candidate[1], 4);
    fprintf(output, "%d %d %d %d %d %d %d %d %u %u", s->mb_width, s->mb_height, row, col,
            reference, previous_rank, s->vector_candidate_pos, context, first, second);
    for (int rank = 0; rank < 12; ++rank) {
        int x = col + ff_vp56_candidate_predictor_pos[rank][0];
        int y = row + ff_vp56_candidate_predictor_pos[rank][1];
        int kind = -1;
        uint32_t motion = 0;
        if (x >= 0 && x < s->mb_width && y >= 0 && y < s->mb_height) {
            const VP56Macroblock *block = &s->macroblocks[x + s->mb_width * y];
            kind = block->type;
            memcpy(&motion, &block->mv, 4);
        }
        fprintf(output, " %d %u", kind, motion);
    }
    fputc('\n', output);
}
